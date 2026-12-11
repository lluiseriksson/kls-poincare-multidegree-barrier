import copy
import json
from fractions import Fraction
from pathlib import Path
import sys

import mpmath as mp
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import verify_zero_float as vzf

CERT_PATH = Path(__file__).resolve().parents[1] / "certs" / "kls_cert.json"


def _write_mutated(tmp_path: Path, mutator):
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"), parse_float=str)
    mutator(data)
    p = tmp_path / "mutated.json"
    p.write_text(json.dumps(data), encoding="utf-8")
    return p


def test_01_ast_self_audit_clean():
    counts = vzf.ast_self_audit(Path(vzf.__file__).resolve())
    assert counts == (0, 0, 0, 0)


def test_02_full_positive_certificate_passes():
    res = vzf.verify_certificate(CERT_PATH, run_self_audit=True)
    assert res["B3"] == Fraction(601, 20)
    assert res["K_tail"] == Fraction(448, 25)
    assert res["C_tail"] == Fraction(71, 40)
    assert res["M0"] == Fraction(79, 4)
    assert res["C_P"] == Fraction(83, 4)
    assert res["C20c_ub"] == Fraction(1009239, 125000)
    assert res["margin_b3"] > 0
    assert res["E_d0"] > 0


def test_03_independent_mpmath_50dps_crosscheck():
    mp.mp.dps = 50
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"), parse_float=str)
    b3 = cert["block3_uniform_infinite_tail"]
    Kt = mp.mpf(Fraction(b3["K_tail"]).numerator) / Fraction(b3["K_tail"]).denominator
    Ct = mp.mpf(Fraction(b3["C_tail"]).numerator) / Fraction(b3["C_tail"]).denominator
    r_base = mp.mpf(Fraction(b3["r_base"]).numerator) / Fraction(b3["r_base"]).denominator
    assert r_base >= mp.sqrt(Ct / Kt)
    assert mp.sqrt(mp.mpf(2) / Kt) <= mp.mpf("1.5") * mp.sqrt(Ct / Kt)

    b4 = cert["block4_lyapunov_operator"]
    CP = mp.mpf(Fraction(b4["C_P"]).numerator) / Fraction(b4["C_P"]).denominator
    C20c_ub = mp.mpf(Fraction(b4["C_20c_ub"]).numerator) / Fraction(b4["C_20c_ub"]).denominator
    assert mp.sqrt(mp.pi * CP) < C20c_ub
    assert mp.mpf(355) / 113 > mp.pi
    assert float(mp.sqrt(mp.pi * CP)) < 8.073912


def test_04_tamper_block1_B3_rejected(tmp_path):
    def mut(d):
        d["block1_low_degree_poly_U"][0]["K_step"] = "14/1"  # Too aggressive B_3 = 28
    with pytest.raises(AssertionError):
        vzf.verify_certificate(_write_mutated(tmp_path, mut), run_self_audit=False)


def test_05_tamper_block1_concavity_rejected(tmp_path):
    def mut(d):
        d["block1_low_degree_poly_U"][0]["ps"] = ["1", "0", "-5"]  # Breaks concavity / positivity
    with pytest.raises(AssertionError):
        vzf.verify_certificate(_write_mutated(tmp_path, mut), run_self_audit=False)


def test_06_tamper_block2_K_step_rejected(tmp_path):
    def mut(d):
        d["block2_multidegree_telescoping"][0]["K_step"] = "16/1"
    with pytest.raises(AssertionError):
        vzf.verify_certificate(_write_mutated(tmp_path, mut), run_self_audit=False)


def test_07_tamper_block2_nonpositive_alpha_rejected(tmp_path):
    def mut(d):
        d["block2_multidegree_telescoping"][0]["alpha_ints"][0] = 0
    with pytest.raises(AssertionError):
        vzf.verify_certificate(_write_mutated(tmp_path, mut), run_self_audit=False)


def test_08_tamper_block3_K_tail_rejected(tmp_path):
    def mut(d):
        d["block3_uniform_infinite_tail"]["K_tail"] = "17/1"
    with pytest.raises(AssertionError):
        vzf.verify_certificate(_write_mutated(tmp_path, mut), run_self_audit=False)


def test_09_tamper_block3_C_tail_envelope_rejected(tmp_path):
    def mut(d):
        d["block3_uniform_infinite_tail"]["C_tail"] = "1/1"
    with pytest.raises(AssertionError):
        vzf.verify_certificate(_write_mutated(tmp_path, mut), run_self_audit=False)


def test_10_tamper_block4_M0_below_threshold_rejected(tmp_path):
    def mut(d):
        d["block4_lyapunov_operator"]["M0"] = "19/1"
        d["block4_lyapunov_operator"]["C_P"] = "20/1"
    with pytest.raises(AssertionError):
        vzf.verify_certificate(_write_mutated(tmp_path, mut), run_self_audit=False)


def test_11_tamper_block4_pi_ub_too_small_rejected(tmp_path):
    def mut(d):
        d["block4_lyapunov_operator"]["pi_ub"] = "314/100"
    with pytest.raises(AssertionError):
        vzf.verify_certificate(_write_mutated(tmp_path, mut), run_self_audit=False)


def test_12_tamper_float_string_rejected(tmp_path):
    def mut(d):
        d["block4_lyapunov_operator"]["M0"] = "19.75"
    with pytest.raises(AssertionError):
        vzf.verify_certificate(_write_mutated(tmp_path, mut), run_self_audit=False)
