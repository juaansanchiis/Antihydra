#!/usr/bin/env python3
"""Genera AntihydraCert<N>.lean en Lean 4 puro (sin Mathlib, sorry ni native_decide)."""
import sys


def v2(n: int) -> int:
    c = 0
    while n > 0 and n % 2 == 0:
        n //= 2
        c += 1
    return c


def even_step(w: int):
    y = (3 * w) // 2
    r = v2(y - 1)
    q = (y - 1) // (2 ** r)
    return 1 + (3 ** r) * q, r, q


def generate(n_steps: int) -> str:
    rows = []
    w = 12
    sr = 0
    for m in range(n_steps):
        wn, r, q = even_step(w)
        sr_next = sr + r
        rows.append((m, r, q, wn, sr_next))
        w = wn
        sr = sr_next

    even_time = n_steps + sr
    ns = f"AntihydraCert{n_steps}"
    lines = [
        f"/-!",
        f"# {ns}.lean",
        f"Certificado autónomo en Lean 4 puro (sin Mathlib, sin `sorry`, sin `native_decide`)",
        f"para los primeros {n_steps} pasos pares de Antihydra desde `w_0 = 12`:",
        f"- `sumR {n_steps} 12 = {sr}` (tiempo descomprimido `evenTime = {even_time}`).",
        f"- `∀ m, m ≤ {n_steps} → sumR m 12 ≤ 2 * m`.",
        f"-/",
        "",
        f"namespace {ns}",
        "",
        "def vp (p : Nat) (n : Nat) : Nat :=",
        "  if hp : p ≥ 2 then",
        "    if hn : n = 0 then 0",
        "    else if hdiv : n % p = 0 then",
        "      1 + vp p (n / p)",
        "    else 0",
        "  else 0",
        "termination_by n",
        "decreasing_by",
        "  exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)",
        "",
        "def v2 (n : Nat) : Nat := vp 2 n",
        "",
        "theorem vp_of_not_dvd (p q : Nat) (hp : p ≥ 2) (hnd : q % p ≠ 0) :",
        "    vp p q = 0 := by",
        "  have hq : q ≠ 0 := by intro hz; subst hz; simp at hnd",
        "  rw [vp]",
        "  simp only [hp, ↓reduceDIte, hq, hnd]",
        "",
        "theorem vp_mul_self (p k : Nat) (hp : p ≥ 2) (hk : k > 0) :",
        "    vp p (p * k) = 1 + vp p k := by",
        "  have hnz : p * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)",
        "  have hmod : (p * k) % p = 0 := Nat.mul_mod_right p k",
        "  rw [vp]",
        "  simp only [hp, ↓reduceDIte, hnz, hmod]",
        "  rw [Nat.mul_div_cancel_left k (by omega)]",
        "",
        "theorem vp_pow_mul (p r q : Nat) (hp : p ≥ 2) (hq : q > 0) :",
        "    vp p (p ^ r * q) = r + vp p q := by",
        "  induction r with",
        "  | zero => simp",
        "  | succ r ih =>",
        "    have hpow : p ^ (r + 1) * q = p * (p ^ r * q) := by",
        "      rw [Nat.pow_succ, Nat.mul_comm (p ^ r) p, Nat.mul_assoc]",
        "    have hpos : p ^ r * q > 0 := Nat.mul_pos (Nat.pow_pos (by omega)) hq",
        "    rw [hpow, vp_mul_self p (p ^ r * q) hp hpos, ih]",
        "    omega",
        "",
        "theorem v2_eq_of_eq (n r q : Nat) (hq : q % 2 = 1) (heq : n = 2 ^ r * q) :",
        "    v2 n = r := by",
        "  have hqpos : q > 0 := by omega",
        "  unfold v2",
        "  rw [heq, vp_pow_mul 2 r q (by omega) hqpos, vp_of_not_dvd 2 q (by omega) (by omega)]",
        "  omega",
        "",
        "def evenStepR (w : Nat) : Nat := v2 ((3 * w) / 2 - 1)",
        "",
        "def evenStepW (w : Nat) : Nat :=",
        "  let y := (3 * w) / 2",
        "  let r := v2 (y - 1)",
        "  1 + 3 ^ r * ((y - 1) / 2 ^ r)",
        "",
        "def iterEven : Nat → Nat → Nat",
        "  | 0, w => w",
        "  | m + 1, w => evenStepW (iterEven m w)",
        "",
        "def sumR : Nat → Nat → Nat",
        "  | 0, _ => 0",
        "  | m + 1, w => sumR m w + evenStepR (iterEven m w)",
        "",
        "theorem cert_step {m w r q wn sr sr_next : Nat}",
        "    (hw : iterEven m 12 = w)",
        "    (hsr : sumR m 12 = sr)",
        "    (hq_odd : q % 2 = 1)",
        "    (hfac : (3 * w) / 2 - 1 = 2 ^ r * q)",
        "    (hwn : 1 + 3 ^ r * q = wn)",
        "    (hsrn : sr + r = sr_next) :",
        "    iterEven (m + 1) 12 = wn ∧ sumR (m + 1) 12 = sr_next := by",
        "  have hr : v2 ((3 * w) / 2 - 1) = r := v2_eq_of_eq _ r q hq_odd hfac",
        "  constructor",
        "  · change evenStepW (iterEven m 12) = wn",
        "    rw [hw]; unfold evenStepW; dsimp only",
        "    rw [hr, hfac, Nat.mul_div_cancel_left q (Nat.pow_pos (by omega))]",
        "    exact hwn",
        "  · change sumR m 12 + evenStepR (iterEven m 12) = sr_next",
        "    rw [hsr, hw]; unfold evenStepR; rw [hr]; exact hsrn",
        "",
        "theorem step_0 : iterEven 0 12 = 12 ∧ sumR 0 12 = 0 := ⟨rfl, rfl⟩",
        "",
    ]

    for m, r, q, wn, srn in rows:
        lines.append(
            f"theorem step_{m + 1} : iterEven {m + 1} 12 = {wn} ∧ sumR {m + 1} 12 = {srn} :=\n"
            f"  cert_step step_{m}.1 step_{m}.2 (q := {q}) (r := {r}) rfl rfl rfl rfl\n"
        )

    lines.append(f"theorem cert_{n_steps}_summary :")
    lines.append(f"    iterEven {n_steps} 12 = {w} ∧ sumR {n_steps} 12 = {sr} ∧ {n_steps} + sumR {n_steps} 12 = {even_time} :=")
    lines.append(f"  ⟨step_{n_steps}.1, step_{n_steps}.2, by rw [step_{n_steps}.2]⟩")
    lines.append("")
    lines.append(f"theorem antihydra_sumR_le_{n_steps} : ∀ m, m ≤ {n_steps} → sumR m 12 ≤ 2 * m")
    for m in range(n_steps + 1):
        lines.append(f"  | {m}, _ => by rw [step_{m}.2]; decide")
    lines.append(f"  | _ + {n_steps + 1}, h => by omega")
    lines.append("")
    lines.append(f"end {ns}")
    lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    if n < 0:
        raise SystemExit("N debe ser >= 0")
    out = f"AntihydraCert{n}.lean"
    with open(out, "w", encoding="utf-8") as f:
        f.write(generate(n))
    print(f"Generado {out} (N={n})")