/-
  Antihydra: Formalización en Lean 4 (núcleo puro, sin Mathlib)
  de las reducciones exactas, invariantes 2-ádicos/3-ádicos, potencial de Lyapunov
  y puente v_3(w_{m+1} - 1) = r_m = v_2((3/2)w_m - 1).

  Compatibilidad: núcleo puro de Lean 4 (sin Mathlib, sin `sorry`).
-/

namespace Antihydra

/-- Mapa canónico de Hydra / Antihydra: H(h) = h + ⌊h/2⌋. -/
def stepH (h : Nat) : Nat :=
  h + h / 2

/-- Mapa desplazado z = b + 4:
    T_0(z) = 3z/2 si z es par, T_1(z) = (3z - 1)/2 si z es impar. -/
def stepZ (z : Nat) : Nat :=
  if z % 2 = 0 then (3 * z) / 2 else (3 * z - 1) / 2

/-- Inversa exacta usando el residuo módulo 3. -/
def invZ (y : Nat) : Nat :=
  if y % 3 = 0 then (2 * y) / 3 else (2 * y + 1) / 3

/-- 1. Equivalencia exacta: stepZ coincide idénticamente con stepH (z = b + 4 = h). -/
theorem stepZ_eq_stepH (h : Nat) : stepZ h = stepH h := by
  unfold stepZ stepH
  by_cases hp : h % 2 = 0
  · rw [ite_eq_left hp]; omega
  · rw [ite_eq_right hp]; omega

/-- 2. El residuo módulo 3 de stepZ(z) codifica exactamente la paridad de z. -/
theorem stepZ_mod3_eq_parity (z : Nat) : stepZ z % 3 = z % 2 := by
  unfold stepZ
  by_cases hp : z % 2 = 0
  · rw [ite_eq_left hp]; omega
  · rw [ite_eq_right hp]; omega

/-- 3. Invariante mod 3: nunca se alcanza la clase 2 (mod 3). -/
theorem stepZ_mod3_ne_two (z : Nat) : stepZ z % 3 ≠ 2 := by
  rw [stepZ_mod3_eq_parity]
  omega

/-- 4. Invertibilidad exacta de stepZ mediante invZ. -/
theorem invZ_stepZ (z : Nat) : invZ (stepZ z) = z := by
  unfold invZ
  rw [stepZ_mod3_eq_parity]
  unfold stepZ
  by_cases hp : z % 2 = 0
  · rw [ite_eq_left hp, ite_eq_left hp]; omega
  · rw [ite_eq_right hp, ite_eq_right hp]; omega

/-- Inyectividad inmediata de stepZ. -/
theorem stepZ_injective : Function.Injective stepZ := by
  intro a b h
  have := congrArg invZ h
  simpa [invZ_stepZ] using this

/-- 5. Identidad del punto fijo z = 1 en la rama impar:
    2 * (T_1(z) - 1) = 3 * (z - 1). -/
theorem stepZ_odd_sub_one (z : Nat) (hodd : z % 2 = 1) :
    2 * (stepZ z - 1) = 3 * (z - 1) := by
  unfold stepZ
  have hne : z % 2 ≠ 0 := by omega
  rw [ite_eq_right hne]
  omega

/-- 6. Condición necesaria sobre el tiempo de parada t:
    si a_t = 2 + 2t - 3*ones = 1, entonces t ≡ 1 (mod 3). -/
theorem halt_time_mod3 (t ones : Nat) (h : 2 + 2 * t = 3 * ones + 1) :
    t % 3 = 1 := by
  omega

/-- 7. Condición de parada afinada módulo 12:
    si z = stepZ z_prev viene de un paso impar y cumple z ≡ 1 (mod 4),
    entonces z ≡ 1 (mod 12). -/
theorem halt_mod12 (z_prev : Nat) (hodd : z_prev % 2 = 1)
    (hmod4 : stepZ z_prev % 4 = 1) :
    stepZ z_prev % 12 = 1 := by
  have hmod3 : stepZ z_prev % 3 = 1 := by
    rw [stepZ_mod3_eq_parity]
    exact hodd
  omega

/-- Valoración p-ádica recursiva (para p ≥ 2; devuelve 0 si n = 0). -/
def vp (p : Nat) (n : Nat) : Nat :=
  if _hp : p ≥ 2 then
    if _hn : n > 0 then
      if n % p = 0 then 1 + vp p (n / p) else 0
    else 0
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self _hn (by omega)

/-- Valoraciones 2-ádica y 3-ádica. -/
def v2 (n : Nat) : Nat := vp 2 n
def v3 (n : Nat) : Nat := vp 3 n

theorem vp_mul_self (p k : Nat) (hp : p ≥ 2) (hk : k > 0) :
    vp p (p * k) = 1 + vp p k := by
  rw [vp]
  have hpk : p * k > 0 := Nat.mul_pos (by omega) hk
  have hmod : (p * k) % p = 0 := Nat.mul_mod_right p k
  have hdiv : (p * k) / p = k := Nat.mul_div_cancel_left k (by omega)
  simp [hp, hpk, hmod, hdiv]

theorem vp_of_not_dvd (p q : Nat) (hp : p ≥ 2) (hnd : q % p ≠ 0) :
    vp p q = 0 := by
  rw [vp]
  by_cases hq : q > 0
  · simp [hp, hq, hnd]
  · simp [hp, hq]

theorem vp_pow_mul (p r q : Nat) (hp : p ≥ 2) (hq : q > 0) :
    vp p (p ^ r * q) = r + vp p q := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpos : p ^ r * q > 0 := Nat.mul_pos (Nat.pow_pos (by omega)) hq
    calc
      vp p (p ^ (r + 1) * q) = vp p (p * (p ^ r * q)) := by
        congr 1; rw [Nat.pow_succ]; ac_rfl
      _ = 1 + vp p (p ^ r * q) := vp_mul_self p (p ^ r * q) hp hpos
      _ = 1 + (r + vp p q) := by rw [ih]
      _ = r + 1 + vp p q := by omega

/-- Multiplicar por un número impar no altera v_2. -/
theorem v2_mul_odd_left (m n : Nat) (hm : m % 2 = 1) :
    v2 (m * n) = v2 n := by
  by_cases hn : n = 0
  · subst hn; simp [v2, vp]
  · have hnpos : n > 0 := Nat.pos_of_ne_zero hn
    have hmpos : m > 0 := by omega
    by_cases he : n % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero he with ⟨k, hk⟩
      have hkpos : k > 0 := by omega
      have hL : v2 (m * n) = 1 + v2 (m * k) := by
        have hrew : m * n = 2 * (m * k) := by rw [hk]; ac_rfl
        rw [hrew]
        exact vp_mul_self 2 (m * k) (by omega) (Nat.mul_pos hmpos hkpos)
      have hR : v2 n = 1 + v2 k := by
        rw [hk]
        exact vp_mul_self 2 k (by omega) hkpos
      rw [hL, hR, v2_mul_odd_left m k hm]
    · have hmn_odd : (m * n) % 2 ≠ 0 := by
        rw [Nat.mul_mod, hm]
        omega
      rw [v2, v2, vp_of_not_dvd 2 (m * n) (by omega) hmn_odd, vp_of_not_dvd 2 n (by omega) he]
termination_by n
decreasing_by
  omega

/-- 8. En todo paso impar (z > 1), la valoración 2-ádica de (z - 1) baja exactamente en 1. -/
theorem v2_stepZ_odd (z : Nat) (hodd : z % 2 = 1) (hz : z > 1) :
    v2 (stepZ z - 1) + 1 = v2 (z - 1) := by
  have h1 : 2 * (stepZ z - 1) = 3 * (z - 1) := stepZ_odd_sub_one z hodd
  have hpos_sz : stepZ z - 1 > 0 := by omega
  have hL : v2 (2 * (stepZ z - 1)) = 1 + v2 (stepZ z - 1) :=
    vp_mul_self 2 (stepZ z - 1) (by omega) hpos_sz
  have hR : v2 (3 * (z - 1)) = v2 (z - 1) :=
    v2_mul_odd_left 3 (z - 1) (by omega)
  have hEq : v2 (2 * (stepZ z - 1)) = v2 (3 * (z - 1)) := by rw [h1]
  omega

/-- Potencial exacto de Lyapunov: Φ(z, a) = a - v_2(z - 1). -/
def phi (z a : Nat) : Int :=
  (a : Int) - (v2 (z - 1) : Int)

/-- 9. Invarianza exacta de Φ en todos los pasos impares (z > 1, a ≥ 1). -/
theorem phi_invariant_odd (z a : Nat) (hodd : z % 2 = 1) (hz : z > 1) (ha : a ≥ 1) :
    phi (stepZ z) (a - 1) = phi z a := by
  unfold phi
  have hv := v2_stepZ_odd z hodd hz
  omega

/-- 2^(v_2(n)) divide siempre a n. -/
theorem pow_v2_dvd (n : Nat) : 2 ^ v2 n ∣ n := by
  by_cases hn : n = 0
  · subst hn; exact ⟨0, by simp⟩
  · by_cases he : n % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero he with ⟨k, hk⟩
      have hkpos : k > 0 := by omega
      have hv : v2 n = 1 + v2 k := by
        rw [hk]
        exact vp_mul_self 2 k (by omega) hkpos
      rw [hv, Nat.pow_add, Nat.pow_one, hk]
      exact Nat.mul_dvd_mul_left 2 (pow_v2_dvd k)
    · have hv : v2 n = 0 := vp_of_not_dvd 2 n (by omega) he
      rw [hv]
      exact ⟨n, by simp⟩
termination_by n
decreasing_by
  omega

/-- Si n > 0, entonces n / 2^(v_2(n)) es impar. -/
theorem div_pow_v2_odd (n : Nat) (hn : n > 0) :
    (n / 2 ^ v2 n) % 2 = 1 := by
  by_cases he : n % 2 = 0
  · rcases Nat.dvd_of_mod_eq_zero he with ⟨k, hk⟩
    have hkpos : k > 0 := by omega
    have hv : v2 n = 1 + v2 k := by
      rw [hk]
      exact vp_mul_self 2 k (by omega) hkpos
    rw [hv, Nat.pow_add, Nat.pow_one, hk]
    have hdiv : (2 * k) / (2 * 2 ^ v2 k) = k / 2 ^ v2 k :=
      Nat.mul_div_mul_left k (2 ^ v2 k) (by omega)
    rw [hdiv]
    exact div_pow_v2_odd k hkpos
  · have hv : v2 n = 0 := vp_of_not_dvd 2 n (by omega) he
    rw [hv, Nat.pow_zero, Nat.div_one]
    omega
termination_by n
decreasing_by
  omega

/-- Un paso de la órbita comprimida sobre valores pares:
    r = v_2((3w/2) - 1), w_next = 1 + 3^r * (((3w/2) - 1) / 2^r). -/
def evenStepR (w : Nat) : Nat :=
  v2 ((3 * w) / 2 - 1)

def evenStepW (w : Nat) : Nat :=
  let y := (3 * w) / 2
  let r := v2 (y - 1)
  1 + 3 ^ r * ((y - 1) / 2 ^ r)

/-- 10. La órbita comprimida evenStepW siempre devuelve un número par. -/
theorem evenStepW_even (w : Nat) (hw : w ≥ 2) :
    evenStepW w % 2 = 0 := by
  unfold evenStepW
  have hy : (3 * w) / 2 - 1 > 0 := by omega
  have hqodd : (((3 * w) / 2 - 1) / 2 ^ v2 ((3 * w) / 2 - 1)) % 2 = 1 :=
    div_pow_v2_odd ((3 * w) / 2 - 1) hy
  have h3pow_odd : 3 ^ v2 ((3 * w) / 2 - 1) % 2 = 1 := by
    induction (v2 ((3 * w) / 2 - 1)) with
    | zero => simp
    | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  dsimp only
  rw [Nat.add_mod, Nat.mul_mod, h3pow_odd, hqodd]

/-- 11. Puente exacto 2-ádico <-> 3-ádico (sin excepción):
    v_3(evenStepW(w) - 1) = evenStepR(w) = v_2((3w/2) - 1)
    para todo w ≥ 2 par. -/
theorem bridge_v3_eq_r (w : Nat) (heven : w % 2 = 0) (hw : w ≥ 2) :
    v3 (evenStepW w - 1) = evenStepR w := by
  unfold evenStepW evenStepR
  dsimp only
  let y := (3 * w) / 2
  let r := v2 (y - 1)
  let q := (y - 1) / 2 ^ r
  have hsub : 1 + 3 ^ r * q - 1 = 3 ^ r * q := Nat.add_sub_cancel_left 1 (3 ^ r * q)
  change v3 (1 + 3 ^ r * q - 1) = r
  rw [hsub]
  have hy_eq : 2 * y = 3 * w := by omega
  have hy_pos : y - 1 > 0 := by omega
  have hymod3 : (y - 1) % 3 = 2 := by
    have : y % 3 = 0 := by omega
    omega
  have hqodd : q % 2 = 1 := div_pow_v2_odd (y - 1) hy_pos
  have hqpos : q > 0 := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hqodd)
  have hq_not_dvd3 : q % 3 ≠ 0 := by
    intro h3q
    have hdvd_y : 2 ^ r ∣ (y - 1) := pow_v2_dvd (y - 1)
    have hmul : y - 1 = 2 ^ r * q := (Nat.mul_div_cancel' hdvd_y).symm
    have h3dvd_y : 3 ∣ (y - 1) := by
      rw [hmul]
      exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h3q) (Nat.dvd_mul_left q (2 ^ r))
    have : (y - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd_y
    omega
  change vp 3 (3 ^ r * q) = r
  rw [vp_pow_mul 3 r q (by omega) hqpos]
  rw [vp_of_not_dvd 3 q (by omega) hq_not_dvd3]
  omega


/-!
## Bloque 2: Ecuación diofántica exacta y cota global 11 < z_t / (3/2)^t ≤ 12
-/

/-- Iteración t veces del mapa stepZ. -/
def iterZ : Nat → Nat → Nat
  | 0, z => z
  | t + 1, z => stepZ (iterZ t z)

/-- Suma ponderada S(t, z_0) = Σ_{i=0}^{t-1} (iterZ i z_0 % 2) · 2^i · 3^(t-1-i). -/
def sumS : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, z => 3 * sumS t z + (iterZ t z % 2) * 2 ^ t

/-- Identidad lineal exacta de un paso: 2 * stepZ(z) + (z % 2) = 3 * z. -/
theorem stepZ_linear (z : Nat) : 2 * stepZ z + z % 2 = 3 * z := by
  unfold stepZ
  by_cases hp : z % 2 = 0
  · rw [ite_eq_left hp]; omega
  · rw [ite_eq_right hp]; omega

/-- 12. Ecuación diofántica global exacta:
    2^t * z_t + S(t, z_0) = 3^t * z_0. -/
theorem diophantine_eq (t z0 : Nat) :
    2 ^ t * iterZ t z0 + sumS t z0 = 3 ^ t * z0 := by
  induction t with
  | zero =>
    simp [iterZ, sumS]
  | succ t ih =>
    simp only [iterZ, sumS]
    have hstep : 2 * stepZ (iterZ t z0) + iterZ t z0 % 2 = 3 * iterZ t z0 :=
      stepZ_linear (iterZ t z0)
    have hmul : 2 ^ t * (2 * stepZ (iterZ t z0) + iterZ t z0 % 2) = 2 ^ t * (3 * iterZ t z0) := by
      rw [hstep]
    have h2 : 2 ^ (t + 1) = 2 ^ t * 2 := by rw [Nat.pow_succ]
    have h3 : 3 ^ (t + 1) = 3 ^ t * 3 := by rw [Nat.pow_succ]
    rw [h2, h3]
    calc
      2 ^ t * 2 * stepZ (iterZ t z0) + (3 * sumS t z0 + iterZ t z0 % 2 * 2 ^ t)
          = 2 ^ t * (2 * stepZ (iterZ t z0) + iterZ t z0 % 2) + 3 * sumS t z0 := by
            rw [Nat.mul_add]
            ac_rfl
      _ = 2 ^ t * (3 * iterZ t z0) + 3 * sumS t z0 := by rw [hmul]
      _ = 3 * (2 ^ t * iterZ t z0 + sumS t z0) := by
            rw [Nat.mul_add]
            ac_rfl
      _ = 3 * (3 ^ t * z0) := by rw [ih]
      _ = 3 ^ t * 3 * z0 := by ac_rfl

/-- Desigualdad auxiliar 2^t ≤ 3^t. -/
theorem pow2_le_pow3 (t : Nat) : 2 ^ t ≤ 3 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih (by omega)

/-- 13. Cota superior exacta sobre S(t, z_0): S(t, z_0) + 2^t ≤ 3^t. -/
theorem sumS_add_pow2_le_pow3 (t z0 : Nat) : sumS t z0 + 2 ^ t ≤ 3 ^ t := by
  induction t with
  | zero =>
    simp [sumS]
  | succ t ih =>
    simp only [sumS]
    have hp : iterZ t z0 % 2 ≤ 1 := by omega
    have hterm : iterZ t z0 % 2 * 2 ^ t ≤ 1 * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) hp
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; ac_rfl
    have h3 : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [Nat.pow_succ]; ac_rfl
    rw [h2, h3]
    omega

/-- 14. Banda global exacta para Antihydra (z_0 = 12):
    11 * 3^t < 2^t * z_t ≤ 12 * 3^t, es decir, 11 < z_t / (3/2)^t ≤ 12. -/
theorem global_bound_12 (t : Nat) :
    11 * 3 ^ t < 2 ^ t * iterZ t 12 ∧ 2 ^ t * iterZ t 12 ≤ 12 * 3 ^ t := by
  have hdio : 2 ^ t * iterZ t 12 + sumS t 12 = 3 ^ t * 12 := diophantine_eq t 12
  have hsum : sumS t 12 + 2 ^ t ≤ 3 ^ t := sumS_add_pow2_le_pow3 t 12
  have hpow2_pos : 0 < 2 ^ t := Nat.pow_pos (by omega)
  constructor <;> omega

/-!
## Bloque 1: Inducción global del potencial Φ y del puente 2-ádico <-> 3-ádico
-/

/-- Iteración m veces de la órbita comprimida sobre valores pares. -/
def iterEven : Nat → Nat → Nat
  | 0, w => w
  | m + 1, w => evenStepW (iterEven m w)

/-- Suma acumulada de r_j = v_2((3*w_j/2) - 1) en los primeros m pasos pares. -/
def sumR : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, w => sumR m w + evenStepR (iterEven m w)

/-- Suma acumulada de v_3(w_{j+1} - 1) en los primeros m pasos pares. -/
def sumV3 : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, w => sumV3 m w + v3 (iterEven (m + 1) w - 1)

/-- evenStepW preserva la cota w ≥ 2. -/
theorem evenStepW_ge2 (w : Nat) (hw : w ≥ 2) : evenStepW w ≥ 2 := by
  unfold evenStepW
  dsimp only
  have hy_pos : (3 * w) / 2 - 1 > 0 := by omega
  have hqodd : (((3 * w) / 2 - 1) / 2 ^ v2 ((3 * w) / 2 - 1)) % 2 = 1 :=
    div_pow_v2_odd ((3 * w) / 2 - 1) hy_pos
  have hqpos : ((3 * w) / 2 - 1) / 2 ^ v2 ((3 * w) / 2 - 1) ≥ 1 :=
    Nat.pos_of_ne_zero (by intro hz; simp [hz] at hqodd)
  have h3pos : 3 ^ v2 ((3 * w) / 2 - 1) ≥ 1 := Nat.pow_pos (by omega)
  have hmul : 3 ^ v2 ((3 * w) / 2 - 1) * (((3 * w) / 2 - 1) / 2 ^ v2 ((3 * w) / 2 - 1)) ≥ 1 * 1 :=
    Nat.mul_le_mul h3pos hqpos
  omega

theorem iterEven_ge2 (m w : Nat) (hw : w ≥ 2) : iterEven m w ≥ 2 := by
  induction m with
  | zero => exact hw
  | succ m ih => exact evenStepW_ge2 (iterEven m w) ih

theorem iterEven_even (m w : Nat) (he : w % 2 = 0) (hw : w ≥ 2) :
    iterEven m w % 2 = 0 := by
  induction m with
  | zero => exact he
  | succ m ih => exact evenStepW_even (iterEven m w) (iterEven_ge2 m w hw)

/-- 15. Puente 2-ádico <-> 3-ádico globalizado sobre m pasos pares:
    Σ_{j=0}^{m-1} v_3(w_{j+1} - 1) = Σ_{j=0}^{m-1} evenStepR(w_j). -/
theorem sumV3_eq_sumR (m w : Nat) (he : w % 2 = 0) (hw : w ≥ 2) :
    sumV3 m w = sumR m w := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    simp only [sumV3, sumR, iterEven]
    rw [ih]
    have hbr : v3 (evenStepW (iterEven m w) - 1) = evenStepR (iterEven m w) :=
      bridge_v3_eq_r (iterEven m w) (iterEven_even m w he hw) (iterEven_ge2 m w hw)
    rw [hbr]

/-- Contador proyectado a_m = 2 + 2m - Σ_{j=0}^{m-1} r_j tras m pasos pares
    (coincide con el valor mínimo de Φ al final de cada racha de impares). -/
def counterAtEven (m w : Nat) : Int :=
  2 + 2 * (m : Int) - (sumR m w : Int)

/-- 16. Criterio global de no-parada vía valoraciones 3-ádicas:
    si Σ v_3(w_{j+1} - 1) ≤ 2m en el paso par m, entonces counterAtEven m w ≥ 2. -/
theorem counter_ge2_of_sumV3_le (m w : Nat) (he : w % 2 = 0) (hw : w ≥ 2)
    (hbound : sumV3 m w ≤ 2 * m) :
    counterAtEven m w ≥ 2 := by
  unfold counterAtEven
  rw [← sumV3_eq_sumR m w he hw]
  omega

/-- Consecuencia directa para la órbita de Antihydra (w_0 = 12). -/
theorem antihydra_no_drop_of_v3_bound (m : Nat)
    (hbound : sumV3 m 12 ≤ 2 * m) :
    counterAtEven m 12 ≥ 2 :=
  counter_ge2_of_sumV3_le m 12 (by omega) (by omega) hbound

/-!
## Bloque 3: Máquina de Turing de 6 estados `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`
-/

/-- Los 6 estados de Antihydra. -/
inductive State where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- Dirección del cabezal. -/
inductive Dir where
  | L | R
  deriving DecidableEq, Repr

/-- Configuración de la cinta (`left` invertida: el primer elemento está justo a la izquierda). -/
structure Config where
  left  : List Bool
  head  : Bool
  right : List Bool
  state : State
  deriving DecidableEq, Repr

/-- Tabla de transiciones exacta: `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`. -/
def tmTrans : State → Bool → Option (Bool × Dir × State)
  | .A, false => some (true,  .R, .B)
  | .A, true  => some (true,  .R, .A)
  | .B, false => some (false, .L, .C)
  | .B, true  => some (true,  .L, .E)
  | .C, false => some (true,  .L, .D)
  | .C, true  => some (true,  .L, .C)
  | .D, false => some (true,  .L, .A)
  | .D, true  => some (false, .L, .B)
  | .E, false => some (true,  .L, .F)
  | .E, true  => some (true,  .R, .E)
  | .F, false => none
  | .F, true  => some (false, .R, .A)

/-- Un paso de ejecución de la máquina de Turing (`none` indica parada / HALT). -/
def tmStep (cfg : Config) : Option Config :=
  match tmTrans cfg.state cfg.head with
  | none => none
  | some (w, .R, ns) =>
    match cfg.right with
    | []      => some { left := w :: cfg.left, head := false, right := [], state := ns }
    | r :: rs => some { left := w :: cfg.left, head := r,     right := rs, state := ns }
  | some (w, .L, ns) =>
    match cfg.left with
    | []      => some { left := [], head := false, right := w :: cfg.right, state := ns }
    | l :: ls => some { left := ls, head := l,     right := w :: cfg.right, state := ns }

/-- Ejecución de k pasos exactos de la máquina de Turing. -/
def runTM : Nat → Config → Option Config
  | 0, cfg => some cfg
  | k + 1, cfg =>
    match tmStep cfg with
    | none => none
    | some cfg' => runTM k cfg'

/-- Cinta completamente vacía en estado inicial A. -/
def blankConfig : Config :=
  { left := [], head := false, right := [], state := .A }

/-- Bloque de n unos consecutivos. -/
def ones (n : Nat) : List Bool :=
  List.replicate n true

/-- Configuración macro C(a, b) = 0^∞ 1^a 0 1^b [E:0] 0^∞. -/
def macroCfg (a b : Nat) : Config :=
  { left := ones b ++ [false] ++ ones a, head := false, right := [], state := .E }

/-- 17. Arranque exacto desde cinta vacía: en 58 pasos Antihydra llega a C(2, 8)
    (que corresponde a z_0 = b_0 + 4 = 12 en nuestro mapa stepZ). -/
theorem blank_to_macro_2_8 : runTM 58 blankConfig = some (macroCfg 2 8) := by
  rfl

/-- 18. Regla exacta de parada en b = 0: para TODO a, C(a, 0) para (HALT) en 2 pasos. -/
theorem halt_macro_b0 (a : Nat) : runTM 2 (macroCfg a 0) = none := by
  rfl

/-- Lema auxiliar: mover un elemento `true` entre `List.replicate n true` y `l`. -/
theorem replicate_true_append_cons (n : Nat) (l : List Bool) :
    List.replicate n true ++ (true :: l) = true :: (List.replicate n true ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (List.cons true) ih

/-- 19. Barrido lineal exacto del estado E hacia la derecha sobre n unos consecutivos. -/
theorem sweepE_ones (n : Nat) (l r : List Bool) :
    runTM n { left := l, head := true, right := ones n ++ r, state := .E }
      = some { left := ones n ++ l, head := true, right := r, state := .E } := by
  induction n generalizing l with
  | zero =>
    simp [ones, runTM]
  | succ n ih =>
    simp only [ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans] at ih ⊢
    rw [ih (true :: l)]
    simp only [replicate_true_append_cons]

/-- 20. Barrido lineal exacto del estado C hacia la izquierda sobre n unos consecutivos. -/
theorem sweepC_ones (n : Nat) (l r : List Bool) :
    runTM n { left := ones n ++ l, head := true, right := r, state := .C }
      = some { left := l, head := true, right := ones n ++ r, state := .C } := by
  induction n generalizing r with
  | zero =>
    simp [ones, runTM]
  | succ n ih =>
    simp only [ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans] at ih ⊢
    rw [ih (true :: r)]
    simp only [replicate_true_append_cons]

/-!
## Bloque 4: Composición `runTM`, barrido `A` y regla de bombeo `P(a, m+2, n) → P(a, m, n+3)`
-/

/-- 21. Ley de composición para ejecutar j + k pasos consecutivos. -/
theorem runTM_add (j k : Nat) (cfg : Config) :
    runTM (j + k) cfg =
      match runTM j cfg with
      | none => none
      | some cfg' => runTM k cfg' := by
  induction j generalizing cfg with
  | zero =>
    simp [runTM]
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [runTM]
    cases tmStep cfg with
    | none => rfl
    | some cfg' => exact ih cfg'

/-- Si en j pasos llegamos a cfg1 y en k pasos de cfg1 a cfg2, entonces en j + k pasos llegamos a cfg2. -/
theorem runTM_trans {j k : Nat} {c0 c1 c2 : Config}
    (h1 : runTM j c0 = some c1) (h2 : runTM k c1 = some c2) :
    runTM (j + k) c0 = some c2 := by
  rw [runTM_add, h1]
  exact h2

/-- Relación de alcanzabilidad en un número finito de pasos. -/
def Reaches (c1 c2 : Config) : Prop :=
  ∃ k, runTM k c1 = some c2

theorem Reaches.refl (c : Config) : Reaches c c :=
  ⟨0, rfl⟩

theorem Reaches.trans {c1 c2 c3 : Config} (h1 : Reaches c1 c2) (h2 : Reaches c2 c3) :
    Reaches c1 c3 := by
  rcases h1 with ⟨j, hj⟩
  rcases h2 with ⟨k, hk⟩
  exact ⟨j + k, runTM_trans hj hk⟩

/-- 22. Barrido lineal exacto del estado A hacia la derecha sobre n unos consecutivos. -/
theorem sweepA_ones (n : Nat) (l r : List Bool) :
    runTM n { left := l, head := true, right := ones n ++ r, state := .A }
      = some { left := ones n ++ l, head := true, right := r, state := .A } := by
  induction n generalizing l with
  | zero =>
    simp [ones, runTM]
  | succ n ih =>
    simp only [ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans] at ih ⊢
    rw [ih (true :: l)]
    simp only [replicate_true_append_cons]

/-- Configuración interna de bombeo con un `false` de guarda a la derecha:
    P(a, m, n) = 0^∞ 1^a 0 1^m [E:0] 1^n 0^∞. -/
def pumpCfg (a m n : Nat) : Config :=
  { left := ones m ++ [false] ++ ones a, head := false, right := ones n ++ [false], state := .E }

/-- 23. Un ciclo completo de bombeo (exactamente 2n + 12 pasos):
    P(a, m + 2, n) --(2n + 12)--> P(a, m, n + 3) para todo m ≥ 2. -/
theorem pump_step (a m n : Nat) (hm : m ≥ 2) :
    runTM (2 * n + 12) (pumpCfg a (m + 2) n) = some (pumpCfg a m (n + 3)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  -- Descomposición exacta: 2 + n + 3 + (n + 2) + 5 = 2 * n + 12
  have hsteps : 2 * n + 12 = 2 + n + 3 + (n + 2) + 5 := by omega
  rw [hsteps]
  -- Fase 1 (2 pasos): E0 -> F1 -> A1
  let c1 : Config :=
    { left := false :: (ones (m' + 3) ++ [false] ++ ones a),
      head := true,
      right := ones n ++ [false],
      state := .A }
  have h1 : runTM 2 (pumpCfg a (m' + 2 + 2) n) = some c1 := by
    simp only [pumpCfg, c1, ones, Nat.add_assoc, List.replicate_succ, List.cons_append,
      runTM, tmStep, tmTrans]
  -- Fase 2 (n pasos): sweepA sobre ones n
  let c2 : Config :=
    { left := ones n ++ (false :: (ones (m' + 3) ++ [false] ++ ones a)),
      head := true,
      right := [false],
      state := .A }
  have h2 : runTM n c1 = some c2 :=
    sweepA_ones n (false :: (ones (m' + 3) ++ [false] ++ ones a)) [false]
  -- Fase 3 (3 pasos): A1 -> A0 -> B0 -> C1
  let c3 : Config :=
    { left := ones (n + 1) ++ (false :: (ones (m' + 3) ++ [false] ++ ones a)),
      head := true,
      right := [false],
      state := .C }
  have h3 : runTM 3 c2 = some c3 := by
    simp only [c2, c3, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  -- Fase 4 (n + 2 pasos): sweepC sobre ones (n + 1) y el `false` separador
  let c4 : Config :=
    { left := ones (m' + 3) ++ [false] ++ ones a,
      head := false,
      right := ones (n + 2) ++ [false],
      state := .C }
  have h4 : runTM (n + 2) c3 = some c4 := by
    have hsplit : n + 2 = (n + 1) + 1 := by omega
    rw [hsplit]
    have h4a : runTM (n + 1) c3 =
        some { left := false :: (ones (m' + 3) ++ [false] ++ ones a),
               head := true,
               right := ones (n + 1) ++ [false],
               state := .C } :=
      sweepC_ones (n + 1) (false :: (ones (m' + 3) ++ [false] ++ ones a)) [false]
    have h4b : runTM 1
        { left := false :: (ones (m' + 3) ++ [false] ++ ones a),
          head := true,
          right := ones (n + 1) ++ [false],
          state := .C } = some c4 := by
      simp only [c4, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
    exact runTM_trans h4a h4b
  -- Fase 5 (5 pasos): C0 -> D1 -> B1 -> E1 -> E1 -> E0
  have h5 : runTM 5 c4 = some (pumpCfg a (m' + 2) (n + 3)) := by
    simp only [c4, pumpCfg, ones, List.replicate_succ, List.cons_append,
      runTM, tmStep, tmTrans]
  exact runTM_trans (runTM_trans (runTM_trans (runTM_trans h1 h2) h3) h4) h5

/-- 24. Bombeo iterado t veces por inducción:
    P(a, m + 2*t, n) →* P(a, m, n + 3*t) para todo m ≥ 2. -/
theorem pump_reaches (t a m n : Nat) (hm : m ≥ 2) :
    Reaches (pumpCfg a (m + 2 * t) n) (pumpCfg a m (n + 3 * t)) := by
  induction t generalizing n with
  | zero =>
    simpa using Reaches.refl (pumpCfg a m n)
  | succ t ih =>
    have hm1 : m + 2 * t ≥ 2 := by omega
    have hrew1 : m + 2 * (t + 1) = (m + 2 * t) + 2 := by omega
    have hrew2 : n + 3 * (t + 1) = (n + 3) + 3 * t := by omega
    rw [hrew1, hrew2]
    exact Reaches.trans ⟨2 * n + 12, pump_step a (m + 2 * t) n hm1⟩ (ih (n + 3))

/-!
## Bloque 5: Reglas terminales y reducción completa de la TM a `stepZ` / `macroCfg`
-/

/-- 25. Transición terminal par (exactamente 2a + 3n + 26 pasos, a ≥ 1):
    P(a, 2, n) --(2a + 3n + 26)--> C(a + 2, n + 5). -/
theorem pump_end_even (a n : Nat) (ha : a ≥ 1) :
    runTM (2 * a + 3 * n + 26) (pumpCfg a 2 n) = some (macroCfg (a + 2) (n + 5)) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hsteps :
      2 * (a' + 1) + 3 * n + 26 =
        2 + n + 3 + (n + 2) + 3 + (a' + 1) + 4 + (a' + 4) + 5 + (n + 4) := by omega
  rw [hsteps]
  -- Fase 1 (2 pasos): E0 -> F1 -> A1
  let c1 : Config :=
    { left := false :: (ones 1 ++ [false] ++ ones (a' + 1)),
      head := true,
      right := ones n ++ [false],
      state := .A }
  have h1 : runTM 2 (pumpCfg (a' + 1) 2 n) = some c1 := by
    simp only [pumpCfg, c1, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  -- Fase 2 (n pasos): sweepA sobre ones n
  let c2 : Config :=
    { left := ones n ++ (false :: (ones 1 ++ [false] ++ ones (a' + 1))),
      head := true,
      right := [false],
      state := .A }
  have h2 : runTM n c1 = some c2 :=
    sweepA_ones n (false :: (ones 1 ++ [false] ++ ones (a' + 1))) [false]
  -- Fase 3 (3 pasos): A1 -> A0 -> B0 -> C1
  let c3 : Config :=
    { left := ones (n + 1) ++ (false :: (ones 1 ++ [false] ++ ones (a' + 1))),
      head := true,
      right := [false],
      state := .C }
  have h3 : runTM 3 c2 = some c3 := by
    simp only [c2, c3, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  -- Fase 4 (n + 2 pasos): sweepC sobre ones (n + 1) y el `false` separador
  let c4 : Config :=
    { left := ones 1 ++ [false] ++ ones (a' + 1),
      head := false,
      right := ones (n + 2) ++ [false],
      state := .C }
  have h4 : runTM (n + 2) c3 = some c4 := by
    have hsplit : n + 2 = (n + 1) + 1 := by omega
    rw [hsplit]
    have h4a : runTM (n + 1) c3 =
        some { left := false :: (ones 1 ++ [false] ++ ones (a' + 1)),
               head := true,
               right := ones (n + 1) ++ [false],
               state := .C } :=
      sweepC_ones (n + 1) (false :: (ones 1 ++ [false] ++ ones (a' + 1))) [false]
    have h4b : runTM 1
        { left := false :: (ones 1 ++ [false] ++ ones (a' + 1)),
          head := true,
          right := ones (n + 1) ++ [false],
          state := .C } = some c4 := by
      simp only [c4, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
    exact runTM_trans h4a h4b
  -- Fase 5 (3 pasos): C0 -> D1 -> B0 -> C1
  let c5 : Config :=
    { left := ones a',
      head := true,
      right := [false, false] ++ ones (n + 3) ++ [false],
      state := .C }
  have h5 : runTM 3 c4 = some c5 := by
    simp only [c4, c5, ones, List.replicate_zero, List.replicate_succ, List.nil_append, List.cons_append, runTM, tmStep, tmTrans]
  -- Fase 6 (a' + 1 pasos): sweepC sobre ones a' y caída al vacío izquierdo
  let c6 : Config :=
    { left := [],
      head := false,
      right := ones (a' + 1) ++ ([false, false] ++ ones (n + 3) ++ [false]),
      state := .C }
  have h6 : runTM (a' + 1) c5 = some c6 := by
    have h6a : runTM a' c5 =
        some { left := [],
               head := true,
               right := ones a' ++ ([false, false] ++ ones (n + 3) ++ [false]),
               state := .C } :=
      by simpa only [List.append_nil] using sweepC_ones a' [] ([false, false] ++ ones (n + 3) ++ [false])
    have h6b : runTM 1
        { left := [],
          head := true,
          right := ones a' ++ ([false, false] ++ ones (n + 3) ++ [false]),
          state := .C } = some c6 := by
      simp only [c6, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
    exact runTM_trans h6a h6b
  -- Fase 7 (4 pasos): C0 -> D0 -> A0 -> B1 -> E1
  let c7 : Config :=
    { left := [],
      head := true,
      right := ones (a' + 3) ++ ([false, false] ++ ones (n + 3) ++ [false]),
      state := .E }
  have h7 : runTM 4 c6 = some c7 := by
    simp only [c6, c7, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  -- Fase 8 (a' + 4 pasos): sweepE sobre ones (a' + 3) y caída sobre `false`
  let c8 : Config :=
    { left := ones (a' + 4),
      head := false,
      right := false :: (ones (n + 3) ++ [false]),
      state := .E }
  have h8 : runTM (a' + 4) c7 = some c8 := by
    have hsplit : a' + 4 = (a' + 3) + 1 := by omega
    rw [hsplit]
    have h8a : runTM (a' + 3) c7 =
        some { left := ones (a' + 3),
               head := true,
               right := false :: (false :: (ones (n + 3) ++ [false])),
               state := .E } :=
      by simpa only [c7, List.append_nil, List.cons_append, List.nil_append] using sweepE_ones (a' + 3) [] ([false, false] ++ ones (n + 3) ++ [false])
    have h8b : runTM 1
        { left := ones (a' + 3),
          head := true,
          right := false :: (false :: (ones (n + 3) ++ [false])),
          state := .E } = some c8 := by
      simp only [c8, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
    exact runTM_trans h8a h8b
  -- Fase 9 (5 pasos): E0 -> F1 -> A0 -> B1 -> E1
  let c9 : Config :=
    { left := ones 1 ++ [false] ++ ones (a' + 3),
      head := true,
      right := ones (n + 3) ++ [false],
      state := .E }
  have h9 : runTM 5 c8 = some c9 := by
    simp only [c8, c9, ones, List.replicate_zero, List.replicate_succ, List.nil_append, List.cons_append, runTM, tmStep, tmTrans]
  -- Fase 10 (n + 4 pasos): sweepE sobre ones (n + 3) y paso final sobre `false`
  have h10 : runTM (n + 4) c9 = some (macroCfg (a' + 3) (n + 5)) := by
    have hsplit : n + 4 = (n + 3) + 1 := by omega
    rw [hsplit]
    have h10a : runTM (n + 3) c9 =
        some { left := ones (n + 3) ++ (ones 1 ++ [false] ++ ones (a' + 3)),
               head := true,
               right := [false],
               state := .E } :=
      sweepE_ones (n + 3) (ones 1 ++ [false] ++ ones (a' + 3)) [false]
    have h10b : runTM 1
        { left := ones (n + 3) ++ (ones 1 ++ [false] ++ ones (a' + 3)),
          head := true,
          right := [false],
          state := .E } = some (macroCfg (a' + 3) (n + 5)) := by
      simp only [macroCfg, ones, List.replicate_zero, List.replicate_succ, List.nil_append, List.cons_append, List.append_assoc, replicate_true_append_cons, runTM, tmStep, tmTrans]
    exact runTM_trans h10a h10b
  exact runTM_trans (runTM_trans (runTM_trans (runTM_trans (runTM_trans
    (runTM_trans (runTM_trans (runTM_trans (runTM_trans h1 h2) h3) h4) h5) h6) h7) h8) h9) h10

/-- 26. Transición terminal impar (exactamente 3n + 20 pasos, a ≥ 1):
    P(a, 3, n) --(3n + 20)--> C(a - 1, n + 6). -/
theorem pump_end_odd (a n : Nat) (ha : a ≥ 1) :
    runTM (3 * n + 20) (pumpCfg a 3 n) = some (macroCfg (a - 1) (n + 6)) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hsteps : 3 * n + 20 = 2 + n + 3 + (n + 2) + 9 + (n + 4) := by omega
  rw [hsteps]
  -- Fase 1 (2 pasos): E0 -> F1 -> A1
  let c1 : Config :=
    { left := false :: (ones 2 ++ [false] ++ ones (a' + 1)),
      head := true,
      right := ones n ++ [false],
      state := .A }
  have h1 : runTM 2 (pumpCfg (a' + 1) 3 n) = some c1 := by
    simp only [pumpCfg, c1, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  -- Fase 2 (n pasos): sweepA sobre ones n
  let c2 : Config :=
    { left := ones n ++ (false :: (ones 2 ++ [false] ++ ones (a' + 1))),
      head := true,
      right := [false],
      state := .A }
  have h2 : runTM n c1 = some c2 :=
    sweepA_ones n (false :: (ones 2 ++ [false] ++ ones (a' + 1))) [false]
  -- Fase 3 (3 pasos): A1 -> A0 -> B0 -> C1
  let c3 : Config :=
    { left := ones (n + 1) ++ (false :: (ones 2 ++ [false] ++ ones (a' + 1))),
      head := true,
      right := [false],
      state := .C }
  have h3 : runTM 3 c2 = some c3 := by
    simp only [c2, c3, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  -- Fase 4 (n + 2 pasos): sweepC sobre ones (n + 1) y el `false` separador
  let c4 : Config :=
    { left := ones 2 ++ [false] ++ ones (a' + 1),
      head := false,
      right := ones (n + 2) ++ [false],
      state := .C }
  have h4 : runTM (n + 2) c3 = some c4 := by
    have hsplit : n + 2 = (n + 1) + 1 := by omega
    rw [hsplit]
    have h4a : runTM (n + 1) c3 =
        some { left := false :: (ones 2 ++ [false] ++ ones (a' + 1)),
               head := true,
               right := ones (n + 1) ++ [false],
               state := .C } :=
      sweepC_ones (n + 1) (false :: (ones 2 ++ [false] ++ ones (a' + 1))) [false]
    have h4b : runTM 1
        { left := false :: (ones 2 ++ [false] ++ ones (a' + 1)),
          head := true,
          right := ones (n + 1) ++ [false],
          state := .C } = some c4 := by
      simp only [c4, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
    exact runTM_trans h4a h4b
  -- Fase 5 (9 pasos): C0 -> D1 -> B1 -> E0 -> F1 -> A1 -> A0 -> B1 -> E1
  let c5 : Config :=
    { left := ones 2 ++ [false] ++ ones a',
      head := true,
      right := ones (n + 3) ++ [false],
      state := .E }
  have h5 : runTM 9 c4 = some c5 := by
    simp only [c4, c5, ones, List.replicate_zero, List.replicate_succ, List.nil_append, List.cons_append, runTM, tmStep, tmTrans]
  -- Fase 6 (n + 4 pasos): sweepE sobre ones (n + 3) y paso final sobre `false`
  have h6 : runTM (n + 4) c5 = some (macroCfg a' (n + 6)) := by
    have hsplit : n + 4 = (n + 3) + 1 := by omega
    rw [hsplit]
    have h6a : runTM (n + 3) c5 =
        some { left := ones (n + 3) ++ (ones 2 ++ [false] ++ ones a'),
               head := true,
               right := [false],
               state := .E } :=
      sweepE_ones (n + 3) (ones 2 ++ [false] ++ ones a') [false]
    have h6b : runTM 1
        { left := ones (n + 3) ++ (ones 2 ++ [false] ++ ones a'),
          head := true,
          right := [false],
          state := .E } = some (macroCfg a' (n + 6)) := by
      simp only [macroCfg, ones, List.replicate_zero, List.replicate_succ, List.nil_append, List.cons_append, List.append_assoc, replicate_true_append_cons, runTM, tmStep, tmTrans]
    exact runTM_trans h6a h6b
  exact runTM_trans (runTM_trans (runTM_trans (runTM_trans (runTM_trans h1 h2) h3) h4) h5) h6

/-- Paso de entrada desde `macroCfg` (`right = []`) a `pumpCfg` (`right = [true, true, true, false]`). -/
theorem macro_enter_pump (a m : Nat) (hm : m ≥ 2) :
    runTM 12 (macroCfg a (m + 2)) = some (pumpCfg a m 3) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  simp only [macroCfg, pumpCfg, ones, Nat.add_assoc, List.replicate_zero, List.replicate_succ, List.nil_append, List.cons_append,
    runTM, tmStep, tmTrans]

/-- 27. Regla macro completa PAR (k ≥ 2, a ≥ 1):
    C(a, 2k) →* C(a + 2, 3k + 2). -/
theorem macro_even_reaches (a k : Nat) (ha : a ≥ 1) (hk : k ≥ 2) :
    Reaches (macroCfg a (2 * k)) (macroCfg (a + 2) (3 * k + 2)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have h1 : Reaches (macroCfg a (2 * (k' + 2))) (pumpCfg a (2 + 2 * k') 3) := by
    have hrew : 2 * (k' + 2) = (2 + 2 * k') + 2 := by omega
    rw [hrew]
    exact ⟨12, macro_enter_pump a (2 + 2 * k') (by omega)⟩
  have h2 : Reaches (pumpCfg a (2 + 2 * k') 3) (pumpCfg a 2 (3 + 3 * k')) :=
    pump_reaches k' a 2 3 (by omega)
  have h3 : Reaches (pumpCfg a 2 (3 + 3 * k')) (macroCfg (a + 2) (3 * (k' + 2) + 2)) := by
    have hrew : (3 + 3 * k') + 5 = 3 * (k' + 2) + 2 := by omega
    rw [← hrew]
    exact ⟨2 * a + 3 * (3 + 3 * k') + 26, pump_end_even a (3 + 3 * k') ha⟩
  exact h1.trans (h2.trans h3)

/-- 28. Regla macro completa IMPAR (k ≥ 2, a ≥ 1):
    C(a, 2k + 1) →* C(a - 1, 3k + 3). -/
theorem macro_odd_reaches (a k : Nat) (ha : a ≥ 1) (hk : k ≥ 2) :
    Reaches (macroCfg a (2 * k + 1)) (macroCfg (a - 1) (3 * k + 3)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have h1 : Reaches (macroCfg a (2 * (k' + 2) + 1)) (pumpCfg a (3 + 2 * k') 3) := by
    have hrew : 2 * (k' + 2) + 1 = (3 + 2 * k') + 2 := by omega
    rw [hrew]
    exact ⟨12, macro_enter_pump a (3 + 2 * k') (by omega)⟩
  have h2 : Reaches (pumpCfg a (3 + 2 * k') 3) (pumpCfg a 3 (3 + 3 * k')) :=
    pump_reaches k' a 3 3 (by omega)
  have h3 : Reaches (pumpCfg a 3 (3 + 3 * k')) (macroCfg (a - 1) (3 * (k' + 2) + 3)) := by
    have hrew : (3 + 3 * k') + 6 = 3 * (k' + 2) + 3 := by omega
    rw [← hrew]
    exact ⟨3 * (3 + 3 * k') + 20, pump_end_odd a (3 + 3 * k') ha⟩
  exact h1.trans (h2.trans h3)

/-!
## Bloque 6: Frontera `1^n [E:0]` y teorema maestro `blankConfig →* macroCfg (a_t) (z_t - 4)`
-/

/-- Configuración frontera fusionada `1^m [E:0]`. -/
def mergedCfg (m : Nat) : Config :=
  { left := ones m, head := false, right := [], state := .E }

/-- Configuración frontera con un `false` de guarda a la derecha. -/
def mpadCfg (m n : Nat) : Config :=
  { left := ones m, head := false, right := ones n ++ [false], state := .E }

/-- 29. Ciclo de bombeo en la frontera (exactamente 2n + 12 pasos, m ≥ 2). -/
theorem mpad_step (m n : Nat) (hm : m ≥ 2) :
    runTM (2 * n + 12) (mpadCfg (m + 2) n) = some (mpadCfg m (n + 3)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hsteps : 2 * n + 12 = 2 + n + 3 + (n + 2) + 5 := by omega
  rw [hsteps]
  let c1 : Config :=
    { left := false :: ones (m' + 3), head := true, right := ones n ++ [false], state := .A }
  have h1 : runTM 2 (mpadCfg (m' + 2 + 2) n) = some c1 := by
    simp only [mpadCfg, c1, ones, Nat.add_assoc, List.replicate_succ, runTM, tmStep, tmTrans]
  let c2 : Config :=
    { left := ones n ++ (false :: ones (m' + 3)), head := true, right := [false], state := .A }
  have h2 : runTM n c1 = some c2 :=
    sweepA_ones n (false :: ones (m' + 3)) [false]
  let c3 : Config :=
    { left := ones (n + 1) ++ (false :: ones (m' + 3)), head := true, right := [false], state := .C }
  have h3 : runTM 3 c2 = some c3 := by
    simp only [c2, c3, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  let c4 : Config :=
    { left := ones (m' + 3), head := false, right := ones (n + 2) ++ [false], state := .C }
  have h4 : runTM (n + 2) c3 = some c4 := by
    have hsplit : n + 2 = (n + 1) + 1 := by omega
    rw [hsplit]
    have h4a : runTM (n + 1) c3 =
        some { left := false :: ones (m' + 3), head := true, right := ones (n + 1) ++ [false], state := .C } :=
      sweepC_ones (n + 1) (false :: ones (m' + 3)) [false]
    have h4b : runTM 1
        { left := false :: ones (m' + 3), head := true, right := ones (n + 1) ++ [false], state := .C } = some c4 := by
      simp only [c4, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
    exact runTM_trans h4a h4b
  have h5 : runTM 5 c4 = some (mpadCfg (m' + 2) (n + 3)) := by
    simp only [c4, mpadCfg, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  exact runTM_trans (runTM_trans (runTM_trans (runTM_trans h1 h2) h3) h4) h5

theorem mpad_reaches (t m n : Nat) (hm : m ≥ 2) :
    Reaches (mpadCfg (m + 2 * t) n) (mpadCfg m (n + 3 * t)) := by
  induction t generalizing n with
  | zero =>
    simpa using Reaches.refl (mpadCfg m n)
  | succ t ih =>
    have hm1 : m + 2 * t ≥ 2 := by omega
    have hrew1 : m + 2 * (t + 1) = (m + 2 * t) + 2 := by omega
    have hrew2 : n + 3 * (t + 1) = (n + 3) + 3 * t := by omega
    rw [hrew1, hrew2]
    exact Reaches.trans ⟨2 * n + 12, mpad_step (m + 2 * t) n hm1⟩ (ih (n + 3))

/-- 30. Entrada desde `mergedCfg (m + 2)` a `mpadCfg m 3` en 12 pasos (m ≥ 2). -/
theorem merged_enter_mpad (m : Nat) (hm : m ≥ 2) :
    runTM 12 (mergedCfg (m + 2)) = some (mpadCfg m 3) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  simp only [mergedCfg, mpadCfg, ones, Nat.add_assoc, List.replicate_zero, List.replicate_succ,
    List.nil_append, List.cons_append, runTM, tmStep, tmTrans]

/-- 31. `mpadCfg 3 n` para (HALT) en exactamente 2n + 12 pasos. -/
theorem mpad_3_halts (n : Nat) : runTM (2 * n + 12) (mpadCfg 3 n) = none := by
  have hsteps : 2 * n + 12 = 2 + n + 3 + (n + 2) + 5 := by omega
  rw [hsteps]
  let c1 : Config :=
    { left := false :: ones 2, head := true, right := ones n ++ [false], state := .A }
  have h1 : runTM 2 (mpadCfg 3 n) = some c1 := by
    simp only [mpadCfg, c1, ones, List.replicate_zero, List.replicate_succ, runTM, tmStep, tmTrans]
  let c2 : Config :=
    { left := ones n ++ (false :: ones 2), head := true, right := [false], state := .A }
  have h2 : runTM n c1 = some c2 :=
    sweepA_ones n (false :: ones 2) [false]
  let c3 : Config :=
    { left := ones (n + 1) ++ (false :: ones 2), head := true, right := [false], state := .C }
  have h3 : runTM 3 c2 = some c3 := by
    simp only [c2, c3, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  let c4 : Config :=
    { left := ones 2, head := false, right := ones (n + 2) ++ [false], state := .C }
  have h4 : runTM (n + 2) c3 = some c4 := by
    have hsplit : n + 2 = (n + 1) + 1 := by omega
    rw [hsplit]
    have h4a : runTM (n + 1) c3 =
        some { left := false :: ones 2, head := true, right := ones (n + 1) ++ [false], state := .C } :=
      sweepC_ones (n + 1) (false :: ones 2) [false]
    have h4b : runTM 1
        { left := false :: ones 2, head := true, right := ones (n + 1) ++ [false], state := .C } = some c4 := by
      simp only [c4, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
    exact runTM_trans h4a h4b
  have h5 : runTM 5 c4 = none := by
    simp only [c4, ones, List.replicate_zero, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  rw [runTM_add, runTM_trans (runTM_trans (runTM_trans h1 h2) h3) h4]
  exact h5

/-- 32. Toda cadena impar `1^(2k+1) [E:0]` (k ≥ 1) PARA (HALT). -/
theorem merged_odd_halts (k : Nat) (hk : k ≥ 1) :
    ∃ s, runTM s (mergedCfg (2 * k + 1)) = none := by
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨12, rfl⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hrew : 2 * (k' + 2) + 1 = (3 + 2 * k') + 2 := by omega
    have h1 : Reaches (mergedCfg (2 * (k' + 2) + 1)) (mpadCfg (3 + 2 * k') 3) := by
      rw [hrew]
      exact ⟨12, merged_enter_mpad (3 + 2 * k') (by omega)⟩
    have h2 : Reaches (mpadCfg (3 + 2 * k') 3) (mpadCfg 3 (3 + 3 * k')) :=
      mpad_reaches k' 3 3 (by omega)
    rcases h1.trans h2 with ⟨s1, hs1⟩
    refine ⟨s1 + (2 * (3 + 3 * k') + 12), ?_⟩
    rw [runTM_add, hs1]
    exact mpad_3_halts (3 + 3 * k')

/-- 33. `mpadCfg 2 n` rebota a `macroCfg 2 (n + 5)` en exactamente 3n + 26 pasos. -/
theorem mpad_2_reaches (n : Nat) :
    runTM (3 * n + 26) (mpadCfg 2 n) = some (macroCfg 2 (n + 5)) := by
  have hsteps' : 3 * n + 26 = 2 + n + 3 + (n + 2) + 15 + (n + 4) := by omega
  rw [hsteps']
  let c1 : Config :=
    { left := false :: ones 1, head := true, right := ones n ++ [false], state := .A }
  have h1 : runTM 2 (mpadCfg 2 n) = some c1 := by
    simp only [mpadCfg, c1, ones, List.replicate_zero, List.replicate_succ, runTM, tmStep, tmTrans]
  let c2 : Config :=
    { left := ones n ++ (false :: ones 1), head := true, right := [false], state := .A }
  have h2 : runTM n c1 = some c2 :=
    sweepA_ones n (false :: ones 1) [false]
  let c3 : Config :=
    { left := ones (n + 1) ++ (false :: ones 1), head := true, right := [false], state := .C }
  have h3 : runTM 3 c2 = some c3 := by
    simp only [c2, c3, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
  let c4 : Config :=
    { left := ones 1, head := false, right := ones (n + 2) ++ [false], state := .C }
  have h4 : runTM (n + 2) c3 = some c4 := by
    have hsplit : n + 2 = (n + 1) + 1 := by omega
    rw [hsplit]
    have h4a : runTM (n + 1) c3 =
        some { left := false :: ones 1, head := true, right := ones (n + 1) ++ [false], state := .C } :=
      sweepC_ones (n + 1) (false :: ones 1) [false]
    have h4b : runTM 1
        { left := false :: ones 1, head := true, right := ones (n + 1) ++ [false], state := .C } = some c4 := by
      simp only [c4, ones, List.replicate_succ, List.cons_append, runTM, tmStep, tmTrans]
    exact runTM_trans h4a h4b
  let c5 : Config :=
    { left := ones 1 ++ [false] ++ ones 2, head := true, right := ones (n + 3) ++ [false], state := .E }
  have h5 : runTM 15 c4 = some c5 := by
    simp only [c4, c5, ones, List.replicate_zero, List.replicate_succ,
      List.nil_append, List.cons_append, runTM, tmStep, tmTrans]
  have h6 : runTM (n + 4) c5 = some (macroCfg 2 (n + 5)) := by
    have hsplit : n + 4 = (n + 3) + 1 := by omega
    rw [hsplit]
    have h6a : runTM (n + 3) c5 =
        some { left := ones (n + 3) ++ (ones 1 ++ [false] ++ ones 2),
               head := true, right := [false], state := .E } :=
      sweepE_ones (n + 3) (ones 1 ++ [false] ++ ones 2) [false]
    have h6b : runTM 1
        { left := ones (n + 3) ++ (ones 1 ++ [false] ++ ones 2),
          head := true, right := [false], state := .E } = some (macroCfg 2 (n + 5)) := by
      simp only [macroCfg, ones, List.replicate_zero, List.replicate_succ,
        List.nil_append, List.cons_append, List.append_assoc, replicate_true_append_cons,
        runTM, tmStep, tmTrans]
    exact runTM_trans h6a h6b
  exact runTM_trans (runTM_trans (runTM_trans (runTM_trans (runTM_trans h1 h2) h3) h4) h5) h6

/-- 34. Toda cadena par `1^(2k) [E:0]` (k ≥ 1) rebota a `C(2, 3k + 2)`. -/
theorem merged_even_reaches (k : Nat) (hk : k ≥ 1) :
    Reaches (mergedCfg (2 * k)) (macroCfg 2 (3 * k + 2)) := by
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨26, rfl⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hrew : 2 * (k' + 2) = (2 + 2 * k') + 2 := by omega
    have h1 : Reaches (mergedCfg (2 * (k' + 2))) (mpadCfg (2 + 2 * k') 3) := by
      rw [hrew]
      exact ⟨12, merged_enter_mpad (2 + 2 * k') (by omega)⟩
    have h2 : Reaches (mpadCfg (2 + 2 * k') 3) (mpadCfg 2 (3 + 3 * k')) :=
      mpad_reaches k' 2 3 (by omega)
    have h3 : Reaches (mpadCfg 2 (3 + 3 * k')) (macroCfg 2 (3 * (k' + 2) + 2)) := by
      have hrew2 : (3 + 3 * k') + 5 = 3 * (k' + 2) + 2 := by omega
      rw [← hrew2]
      exact ⟨3 * (3 + 3 * k') + 26, mpad_2_reaches (3 + 3 * k')⟩
    exact h1.trans (h2.trans h3)

/-- Trayectoria del contador `a_t` desde `C(2, 8)` (`z_0 = 12`). -/
def iterMacroA : Nat → Nat
  | 0 => 2
  | t + 1 => if iterZ t 12 % 2 = 0 then iterMacroA t + 2 else iterMacroA t - 1

/-- Valor de `b_t = z_t - 4`. -/
def iterMacroB (t : Nat) : Nat :=
  iterZ t 12 - 4

/-- `stepZ z ≥ z` para todo `z ≥ 1`. -/
theorem stepZ_ge_self (z : Nat) (hz : z ≥ 1) : stepZ z ≥ z := by
  unfold stepZ
  by_cases hp : z % 2 = 0
  · rw [ite_eq_left hp]; omega
  · rw [ite_eq_right hp]; omega

/-- `iterZ t 12 ≥ 12` para todo `t`. -/
theorem iterZ_ge_12 (t : Nat) : iterZ t 12 ≥ 12 := by
  induction t with
  | zero => simp [iterZ]
  | succ t ih =>
    simp only [iterZ]
    have := stepZ_ge_self (iterZ t 12) (by omega)
    omega

/-- Monotonía de la parada: si la máquina para en `j`, sigue parada para todo `j + k`. -/
theorem runTM_none_add (j k : Nat) (cfg : Config) (h : runTM j cfg = none) :
    runTM (j + k) cfg = none := by
  rw [runTM_add, h]

/-- 35. Teorema puente maestro:
    si `a_j ≥ 1` para todo `j < t`, la máquina real desde cinta vacía alcanza
    exactamente `macroCfg (iterMacroA t) (iterMacroB t)`. -/
theorem antihydra_reaches_iterZ (t : Nat) (ha : ∀ j, j < t → iterMacroA j ≥ 1) :
    Reaches blankConfig (macroCfg (iterMacroA t) (iterMacroB t)) := by
  induction t with
  | zero =>
    exact ⟨58, blank_to_macro_2_8⟩
  | succ t ih =>
    have hprev : Reaches blankConfig (macroCfg (iterMacroA t) (iterMacroB t)) :=
      ih (fun j hj => ha j (by omega))
    have hat : iterMacroA t ≥ 1 := ha t (by omega)
    have hzt : iterZ t 12 ≥ 12 := iterZ_ge_12 t
    have hbt_ge8 : iterMacroB t ≥ 8 := by unfold iterMacroB; omega
    have hstep : Reaches (macroCfg (iterMacroA t) (iterMacroB t))
                         (macroCfg (iterMacroA (t + 1)) (iterMacroB (t + 1))) := by
      change Reaches (macroCfg (iterMacroA t) (iterZ t 12 - 4))
        (macroCfg (if iterZ t 12 % 2 = 0 then iterMacroA t + 2 else iterMacroA t - 1) (iterZ (t + 1) 12 - 4))
      by_cases hp : iterZ t 12 % 2 = 0
      · rw [ite_eq_left hp]
        let k := (iterZ t 12 - 4) / 2
        have hk_ge : k ≥ 2 := by omega
        have hb_eq : iterZ t 12 - 4 = 2 * k := by omega
        have hbn_eq : iterZ (t + 1) 12 - 4 = 3 * k + 2 := by
          simp only [iterZ, stepZ, ite_eq_left hp]
          omega
        rw [hb_eq, hbn_eq]
        exact macro_even_reaches (iterMacroA t) k hat hk_ge
      · rw [ite_eq_right hp]
        let k := (iterZ t 12 - 4) / 2
        have hk_ge : k ≥ 2 := by omega
        have hb_eq : iterZ t 12 - 4 = 2 * k + 1 := by omega
        have hbn_eq : iterZ (t + 1) 12 - 4 = 3 * k + 3 := by
          simp only [iterZ, stepZ, ite_eq_right hp]
          omega
        rw [hb_eq, hbn_eq]
        exact macro_odd_reaches (iterMacroA t) k hat hk_ge
    exact hprev.trans hstep

/-- Versión con cota inferior de pasos de `antihydra_reaches_iterZ`:
    en el paso macro `t`, la máquina ha avanzado al menos `58 + t` pasos reales. -/
theorem antihydra_reaches_iterZ_ge (t : Nat) (ha : ∀ j, j < t → iterMacroA j ≥ 1) :
    ∃ s, s ≥ 58 + t ∧ runTM s blankConfig = some (macroCfg (iterMacroA t) (iterMacroB t)) := by
  induction t with
  | zero =>
    exact ⟨58, by omega, blank_to_macro_2_8⟩
  | succ t ih =>
    rcases ih (fun j hj => ha j (by omega)) with ⟨s1, hs1, hrun1⟩
    have hat : iterMacroA t ≥ 1 := ha t (by omega)
    have hzt : iterZ t 12 ≥ 12 := iterZ_ge_12 t
    have hbt_ge8 : iterMacroB t ≥ 8 := by unfold iterMacroB; omega
    have hstep_pos : ∃ d, d ≥ 1 ∧
        runTM d (macroCfg (iterMacroA t) (iterMacroB t)) =
          some (macroCfg (iterMacroA (t + 1)) (iterMacroB (t + 1))) := by
      change ∃ d, d ≥ 1 ∧
        runTM d (macroCfg (iterMacroA t) (iterZ t 12 - 4)) =
          some (macroCfg (if iterZ t 12 % 2 = 0 then iterMacroA t + 2 else iterMacroA t - 1) (iterZ (t + 1) 12 - 4))
      by_cases hp : iterZ t 12 % 2 = 0
      · rw [ite_eq_left hp]
        let k := (iterZ t 12 - 4) / 2
        have hk_ge : k ≥ 2 := by omega
        obtain ⟨k', hk'⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        have hb_eq : iterZ t 12 - 4 = (2 + 2 * k') + 2 := by omega
        have hbn_eq : iterZ (t + 1) 12 - 4 = (3 + 3 * k') + 5 := by
          simp only [iterZ, stepZ, ite_eq_left hp]; omega
        rw [hb_eq, hbn_eq]
        have h1 := macro_enter_pump (iterMacroA t) (2 + 2 * k') (by omega)
        rcases pump_reaches k' (iterMacroA t) 2 3 (by omega) with ⟨dp, hdp⟩
        have h3 := pump_end_even (iterMacroA t) (3 + 3 * k') hat
        exact ⟨12 + dp + (2 * iterMacroA t + 3 * (3 + 3 * k') + 26), by omega,
          runTM_trans (runTM_trans h1 hdp) h3⟩
      · rw [ite_eq_right hp]
        let k := (iterZ t 12 - 4) / 2
        have hk_ge : k ≥ 2 := by omega
        obtain ⟨k', hk'⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        have hb_eq : iterZ t 12 - 4 = (3 + 2 * k') + 2 := by omega
        have hbn_eq : iterZ (t + 1) 12 - 4 = (3 + 3 * k') + 6 := by
          simp only [iterZ, stepZ, ite_eq_right hp]; omega
        rw [hb_eq, hbn_eq]
        have h1 := macro_enter_pump (iterMacroA t) (3 + 2 * k') (by omega)
        rcases pump_reaches k' (iterMacroA t) 3 3 (by omega) with ⟨dp, hdp⟩
        have h3 := pump_end_odd (iterMacroA t) (3 + 3 * k') hat
        exact ⟨12 + dp + (3 * (3 + 3 * k') + 20), by omega,
          runTM_trans (runTM_trans h1 hdp) h3⟩
    rcases hstep_pos with ⟨d, hd, hrun2⟩
    exact ⟨s1 + d, by omega, runTM_trans hrun1 hrun2⟩

/-- 36. Cierre condicional completo de Antihydra en Lean 4:
    si la conjetura abierta (`∀ t, iterMacroA t ≥ 1`) se cumple,
    la máquina real de 6 estados NO PARA en ningún número finito de pasos. -/
theorem antihydra_never_halts_of_conjecture (hconj : ∀ t, iterMacroA t ≥ 1) :
    ∀ K, runTM K blankConfig ≠ none := by
  intro K hhalt
  rcases antihydra_reaches_iterZ_ge K (fun j _ => hconj j) with ⟨s, hs, hrun⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = K + d := ⟨s - K, by omega⟩
  rw [runTM_none_add K d blankConfig hhalt] at hrun
  cases hrun


/-!
## Bloque 7: Tiempos cuadráticos exactos en frontera, bisimulación de ceros finales y parada al primer descenso
-/

/-- 37. Número exacto de pasos de `mpad_reaches`: `t * (2n + 3t + 9)`. -/
theorem mpad_reaches_exact (t m n : Nat) (hm : m ≥ 2) :
    runTM (t * (2 * n + 3 * t + 9)) (mpadCfg (m + 2 * t) n) = some (mpadCfg m (n + 3 * t)) := by
  induction t generalizing n with
  | zero =>
    simp [runTM]
  | succ t ih =>
    have hm1 : m + 2 * t ≥ 2 := by omega
    have hrew1 : m + 2 * (t + 1) = (m + 2 * t) + 2 := by omega
    have hrew2 : n + 3 * (t + 1) = (n + 3) + 3 * t := by omega
    have hsteps :
        (t + 1) * (2 * n + 3 * (t + 1) + 9) =
          (2 * n + 12) + t * (2 * (n + 3) + 3 * t + 9) := by
      have h1 : (t + 1) * (2 * n + 3 * (t + 1) + 9) =
          t * (2 * n + 3 * t + 12) + (2 * n + 3 * t + 12) := by
        rw [show 2 * n + 3 * (t + 1) + 9 = 2 * n + 3 * t + 12 by omega, Nat.add_mul, Nat.one_mul]
      have h2 : t * (2 * (n + 3) + 3 * t + 9) = t * (2 * n + 3 * t + 12) + t * 3 := by
        rw [show 2 * (n + 3) + 3 * t + 9 = (2 * n + 3 * t + 12) + 3 by omega, Nat.mul_add]
      have h3 : t * 3 = 3 * t := Nat.mul_comm t 3
      omega
    rw [hsteps, hrew1, hrew2]
    exact runTM_trans (mpad_step (m + 2 * t) n hm1) (ih (n + 3))

/-- 38. Fórmula cuadrática exacta de parada: `1^(2k+1) [E:0]` (`k ≥ 1`) para en `3k² + 9k` pasos. -/
theorem merged_odd_halts_exact (k : Nat) (hk : k ≥ 1) :
    runTM (3 * k * k + 9 * k) (mergedCfg (2 * k + 1)) = none := by
  by_cases hk1 : k = 1
  · subst hk1
    rfl
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hrew : 2 * (k' + 2) + 1 = (3 + 2 * k') + 2 := by omega
    have hsteps :
        3 * (k' + 2) * (k' + 2) + 9 * (k' + 2) =
          12 + k' * (2 * 3 + 3 * k' + 9) + (2 * (3 + 3 * k') + 12) := by
      have hL : 3 * (k' + 2) * (k' + 2) = 3 * k' * k' + 12 * k' + 12 := by
        calc 3 * (k' + 2) * (k' + 2)
            = (3 * k' + 6) * (k' + 2) := by rw [show 3 * (k' + 2) = 3 * k' + 6 by omega]
          _ = (3 * k' + 6) * k' + (3 * k' + 6) * 2 := by rw [Nat.mul_add]
          _ = (3 * k' * k' + 6 * k') + (6 * k' + 12) := by
              rw [Nat.add_mul, Nat.add_mul]
              have : 3 * k' * 2 = 6 * k' := by omega
              rw [this]
          _ = 3 * k' * k' + 12 * k' + 12 := by omega
      have hR : k' * (2 * 3 + 3 * k' + 9) = 3 * k' * k' + 15 * k' := by
        calc k' * (2 * 3 + 3 * k' + 9)
            = k' * (3 * k' + 15) := by rw [show 2 * 3 + 3 * k' + 9 = 3 * k' + 15 by omega]
          _ = k' * (3 * k') + k' * 15 := by rw [Nat.mul_add]
          _ = 3 * k' * k' + 15 * k' := by
              have h1 : k' * (3 * k') = 3 * k' * k' := by
                rw [← Nat.mul_assoc, Nat.mul_comm k' 3]
              have h2 : k' * 15 = 15 * k' := Nat.mul_comm k' 15
              rw [h1, h2]
      omega
    have h1 : runTM 12 (mergedCfg (2 * (k' + 2) + 1)) = some (mpadCfg (3 + 2 * k') 3) := by
      rw [hrew]
      exact merged_enter_mpad (3 + 2 * k') (by omega)
    have h2 : runTM (k' * (2 * 3 + 3 * k' + 9)) (mpadCfg (3 + 2 * k') 3) =
        some (mpadCfg 3 (3 + 3 * k')) :=
      mpad_reaches_exact k' 3 3 (by omega)
    have h3 : runTM (2 * (3 + 3 * k') + 12) (mpadCfg 3 (3 + 3 * k')) = none :=
      mpad_3_halts (3 + 3 * k')
    rw [hsteps, runTM_add, runTM_trans h1 h2]
    exact h3

/-- 39. Fórmula cuadrática exacta de rebote: `1^(2k) [E:0]` (`k ≥ 1`) rebota a `C(2, 3k+2)` en `3k² + 12k + 11` pasos. -/
theorem merged_even_reaches_exact (k : Nat) (hk : k ≥ 1) :
    runTM (3 * k * k + 12 * k + 11) (mergedCfg (2 * k)) = some (macroCfg 2 (3 * k + 2)) := by
  by_cases hk1 : k = 1
  · subst hk1
    rfl
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hrew1 : 2 * (k' + 2) = (2 + 2 * k') + 2 := by omega
    have hrew2 : 3 * (k' + 2) + 2 = (3 + 3 * k') + 5 := by omega
    have hsteps :
        3 * (k' + 2) * (k' + 2) + 12 * (k' + 2) + 11 =
          12 + k' * (2 * 3 + 3 * k' + 9) + (3 * (3 + 3 * k') + 26) := by
      have hL : 3 * (k' + 2) * (k' + 2) = 3 * k' * k' + 12 * k' + 12 := by
        calc 3 * (k' + 2) * (k' + 2)
            = (3 * k' + 6) * (k' + 2) := by rw [show 3 * (k' + 2) = 3 * k' + 6 by omega]
          _ = (3 * k' + 6) * k' + (3 * k' + 6) * 2 := by rw [Nat.mul_add]
          _ = (3 * k' * k' + 6 * k') + (6 * k' + 12) := by
              rw [Nat.add_mul, Nat.add_mul]
              have : 3 * k' * 2 = 6 * k' := by omega
              rw [this]
          _ = 3 * k' * k' + 12 * k' + 12 := by omega
      have hR : k' * (2 * 3 + 3 * k' + 9) = 3 * k' * k' + 15 * k' := by
        calc k' * (2 * 3 + 3 * k' + 9)
            = k' * (3 * k' + 15) := by rw [show 2 * 3 + 3 * k' + 9 = 3 * k' + 15 by omega]
          _ = k' * (3 * k') + k' * 15 := by rw [Nat.mul_add]
          _ = 3 * k' * k' + 15 * k' := by
              have h1 : k' * (3 * k') = 3 * k' * k' := by
                rw [← Nat.mul_assoc, Nat.mul_comm k' 3]
              have h2 : k' * 15 = 15 * k' := Nat.mul_comm k' 15
              rw [h1, h2]
      omega
    have h1 : runTM 12 (mergedCfg (2 * (k' + 2))) = some (mpadCfg (2 + 2 * k') 3) := by
      rw [hrew1]
      exact merged_enter_mpad (2 + 2 * k') (by omega)
    have h2 : runTM (k' * (2 * 3 + 3 * k' + 9)) (mpadCfg (2 + 2 * k') 3) =
        some (mpadCfg 2 (3 + 3 * k')) :=
      mpad_reaches_exact k' 2 3 (by omega)
    have h3 : runTM (3 * (3 + 3 * k') + 26) (mpadCfg 2 (3 + 3 * k')) =
        some (macroCfg 2 (3 * (k' + 2) + 2)) := by
      rw [hrew2]
      exact mpad_2_reaches (3 + 3 * k')
    rw [hsteps]
    exact runTM_trans (runTM_trans h1 h2) h3

/-- Elimina los `false` (blancos) finales de una mitad de cinta. -/
def normZeros : List Bool → List Bool
  | [] => []
  | b :: bs =>
    match normZeros bs with
    | [] => if b then [true] else []
    | rest => b :: rest

/-- Normaliza ambos lados de la cinta eliminando blancos finales. -/
def normCfg (cfg : Config) : Config :=
  { left := normZeros cfg.left, head := cfg.head, right := normZeros cfg.right, state := cfg.state }

/-- Añadir una celda al frente y normalizar solo depende de la normalización previa. -/
def normCons (b : Bool) (r : List Bool) : List Bool :=
  match r with
  | [] => if b then [true] else []
  | rest => b :: rest

theorem normZeros_cons (b : Bool) (bs : List Bool) :
    normZeros (b :: bs) = normCons b (normZeros bs) := by
  rfl

theorem normZeros_idem (l : List Bool) : normZeros (normZeros l) = normZeros l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [normZeros]
    cases h : normZeros bs with
    | nil =>
      cases b <;> rfl
    | cons x xs =>
      rw [h] at ih
      change normCons b (normZeros (x :: xs)) = b :: x :: xs
      rw [ih]
      rfl

theorem normCfg_idem (cfg : Config) : normCfg (normCfg cfg) = normCfg cfg := by
  simp [normCfg, normZeros_idem]

/-- `normZeros (ones m ++ [false]) = ones m`. -/
theorem normZeros_ones_append_false (m : Nat) :
    normZeros (ones m ++ [false]) = ones m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change normCons true (normZeros (ones m ++ [false])) = true :: ones m
    rw [ih]
    cases m <;> rfl

/-- `normZeros (ones m) = ones m`. -/
theorem normZeros_ones (m : Nat) : normZeros (ones m) = ones m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change normCons true (normZeros (ones m)) = true :: ones m
    rw [ih]
    cases m <;> rfl

theorem normCfg_macro0_eq_merged (m : Nat) :
    normCfg (macroCfg 0 m) = normCfg (mergedCfg m) := by
  have h0 : ones 0 = [] := rfl
  simp only [normCfg, macroCfg, mergedCfg, h0, List.append_nil]
  rw [normZeros_ones_append_false, normZeros_ones]

/-- Un paso de `tmStep` preserva la equivalencia módulo blancos finales. -/
theorem tmStep_normCfg (cfg : Config) :
    (tmStep cfg).map normCfg = (tmStep (normCfg cfg)).map normCfg := by
  cases h : tmTrans cfg.state cfg.head with
  | none =>
    simp [tmStep, normCfg, h]
  | some t =>
    rcases t with ⟨w, d, ns⟩
    cases d with
    | R =>
      cases hr : cfg.right with
      | nil =>
        simp [tmStep, normCfg, h, hr, normZeros, normZeros_idem]
      | cons r rs =>
        simp only [tmStep, normCfg, h, hr, Option.map_some]
        cases hnr : normZeros rs with
        | nil =>
          cases r <;> simp [normCfg, normZeros, hnr, normZeros_idem]
        | cons x xs =>
          have hi : normZeros (x :: xs) = x :: xs := by
            have := normZeros_idem rs
            rwa [hnr] at this
          have hrr : normZeros (r :: rs) = r :: x :: xs := by
            simp [normZeros, hnr]
          rw [hrr]
          simp only [Option.map_some, normCfg, normZeros_cons, hi, normZeros_idem]
    | L =>
      cases hl : cfg.left with
      | nil =>
        simp [tmStep, normCfg, h, hl, normZeros, normZeros_idem]
      | cons l ls =>
        simp only [tmStep, normCfg, h, hl, Option.map_some]
        cases hnl : normZeros ls with
        | nil =>
          cases l <;> simp [normCfg, normZeros, hnl, normZeros_idem]
        | cons x xs =>
          have hi : normZeros (x :: xs) = x :: xs := by
            have := normZeros_idem ls
            rwa [hnl] at this
          have hll : normZeros (l :: ls) = l :: x :: xs := by
            simp [normZeros, hnl]
          rw [hll]
          simp only [Option.map_some, normCfg, normZeros_cons, hi, normZeros_idem]

/-- 40. Bisimulación de `runTM` con `normCfg` para todo número de pasos `n`. -/
theorem runTM_normCfg (n : Nat) (cfg : Config) :
    (runTM n cfg).map normCfg = (runTM n (normCfg cfg)).map normCfg := by
  induction n generalizing cfg with
  | zero =>
    simp [runTM, normCfg_idem]
  | succ n ih =>
    simp only [runTM]
    have hstep := tmStep_normCfg cfg
    cases hs1 : tmStep cfg with
    | none =>
      rw [hs1] at hstep
      cases hs2 : tmStep (normCfg cfg) with
      | none => rfl
      | some c2 =>
        rw [hs2] at hstep
        cases hstep
    | some c1 =>
      rw [hs1] at hstep
      cases hs2 : tmStep (normCfg cfg) with
      | none =>
        rw [hs2] at hstep
        cases hstep
      | some c2 =>
        rw [hs2] at hstep
        simp only [Option.map_some] at hstep
        injection hstep with hc
        rw [ih c1, hc, ← ih c2]

/-- 41. `macroCfg 0 (2k+1)` (`k ≥ 1`) para en exactamente `3k² + 9k` pasos. -/
theorem macro0_odd_halts_exact (k : Nat) (hk : k ≥ 1) :
    runTM (3 * k * k + 9 * k) (macroCfg 0 (2 * k + 1)) = none := by
  have hnorm := runTM_normCfg (3 * k * k + 9 * k) (macroCfg 0 (2 * k + 1))
  rw [normCfg_macro0_eq_merged, ← runTM_normCfg, merged_odd_halts_exact k hk] at hnorm
  cases hr : runTM (3 * k * k + 9 * k) (macroCfg 0 (2 * k + 1)) with
  | none => rfl
  | some c =>
    rw [hr] at hnorm
    cases hnorm

/-- `macroCfg 0 (2k)` (`k ≥ 1`) rebota en `3k² + 12k + 11` pasos a una configuración
    cuya cinta normalizada es exactamente `macroCfg 2 (3k+2)`. -/
theorem macro0_even_reaches_norm (k : Nat) (hk : k ≥ 1) :
    ∃ c, runTM (3 * k * k + 12 * k + 11) (macroCfg 0 (2 * k)) = some c ∧
      normCfg c = macroCfg 2 (3 * k + 2) := by
  have hnorm := runTM_normCfg (3 * k * k + 12 * k + 11) (macroCfg 0 (2 * k))
  rw [normCfg_macro0_eq_merged, ← runTM_normCfg, merged_even_reaches_exact k hk] at hnorm
  have htarget : normCfg (macroCfg 2 (3 * k + 2)) = macroCfg 2 (3 * k + 2) := by
    have aux : ∀ l : List Bool, normZeros (l ++ [true, true]) = l ++ [true, true] := by
      intro l
      induction l with
      | nil => rfl
      | cons b bs ih =>
        rw [List.cons_append, normZeros, ih]
        cases bs <;> rfl
    have hL : normZeros (ones (3 * k + 2) ++ [false] ++ ones 2) =
        ones (3 * k + 2) ++ [false] ++ ones 2 :=
      aux (ones (3 * k + 2) ++ [false])
    simp only [normCfg, macroCfg]
    rw [hL]
    rfl
  simp only [Option.map_some] at hnorm
  rw [htarget] at hnorm
  cases hr : runTM (3 * k * k + 12 * k + 11) (macroCfg 0 (2 * k)) with
  | none =>
    rw [hr] at hnorm
    cases hnorm
  | some c =>
    rw [hr] at hnorm
    simp only [Option.map_some] at hnorm
    injection hnorm with hc
    exact ⟨c, rfl, hc⟩

/-- 42. Teorema de parada al primer descenso: si `t` es el primer paso macro con
    `iterMacroA t = 0` y `iterZ t 12 ≡ 1 (mod 6)`, la máquina real de 6 estados PARA. -/
theorem antihydra_first_drop_halts (t : Nat)
    (hprev : ∀ j, j < t → iterMacroA j ≥ 1)
    (hzero : iterMacroA t = 0)
    (hmod : iterZ t 12 % 6 = 1) :
    ∃ K, runTM K blankConfig = none := by
  cases t with
  | zero =>
    simp [iterMacroA] at hzero
  | succ t' =>
    have hat' : iterMacroA t' ≥ 1 := hprev t' (by omega)
    have hodd : iterZ t' 12 % 2 = 1 := by
      by_cases hp : iterZ t' 12 % 2 = 0
      · simp [iterMacroA, hp] at hzero
      · omega
    have hzt'_ge : iterZ t' 12 ≥ 12 := iterZ_ge_12 t'
    have hstep_z : iterZ (t' + 1) 12 = (3 * iterZ t' 12 - 1) / 2 := by
      simp only [iterZ, stepZ]
      have hne : iterZ t' 12 % 2 ≠ 0 := by omega
      rw [ite_eq_right hne]
    have hz_mod4 : iterZ t' 12 % 4 = 1 := by
      rw [hstep_z] at hmod
      omega
    let k := (iterZ t' 12 - 4) / 2
    have hk_ge : k ≥ 2 := by omega
    have hk_even : k % 2 = 0 := by omega
    have hbn_eq : iterMacroB (t' + 1) = 3 * k + 3 := by
      unfold iterMacroB
      rw [hstep_z]
      omega
    let j := (3 * k + 3) / 2
    have hj_ge : j ≥ 1 := by omega
    have hbn_odd : iterMacroB (t' + 1) = 2 * j + 1 := by omega
    rcases antihydra_reaches_iterZ (t' + 1) hprev with ⟨s1, hs1⟩
    rw [hzero, hbn_odd] at hs1
    refine ⟨s1 + (3 * j * j + 9 * j), ?_⟩
    rw [runTM_add, hs1]
    exact macro0_odd_halts_exact j hj_ge


/-!
## Bloque 8: Puente completo entre el mapa comprimido (`iterEven` / `sumV3`) y la máquina real de 6 estados
-/

/-- Aditividad de `iterZ`. -/
theorem iterZ_add (j k z : Nat) : iterZ (j + k) z = iterZ k (iterZ j z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg stepZ ih

/-- 43. Evolución exacta de una racha de `r` pasos impares:
    `iterZ r (1 + 2^r * q) = 1 + 3^r * q`. -/
theorem iterZ_odd_run (r q : Nat) : iterZ r (1 + 2 ^ r * q) = 1 + 3 ^ r * q := by
  induction r generalizing q with
  | zero =>
    simp [iterZ]
  | succ r ih =>
    have hpow2 : 2 ^ (r + 1) * q = 2 * (2 ^ r * q) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
    have hodd : (1 + 2 ^ (r + 1) * q) % 2 = 1 := by omega
    have hstep : stepZ (1 + 2 ^ (r + 1) * q) = 1 + 2 ^ r * (3 * q) := by
      unfold stepZ
      have hne : (1 + 2 ^ (r + 1) * q) % 2 ≠ 0 := by omega
      rw [ite_eq_right hne]
      have hmul : 2 ^ r * (3 * q) = 3 * (2 ^ r * q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ r) 3, Nat.mul_assoc]
      omega
    have hsplit : iterZ (r + 1) (1 + 2 ^ (r + 1) * q) = iterZ r (stepZ (1 + 2 ^ (r + 1) * q)) := by
      have hcomm : r + 1 = 1 + r := Nat.add_comm r 1
      calc iterZ (r + 1) (1 + 2 ^ (r + 1) * q)
          = iterZ (1 + r) (1 + 2 ^ (r + 1) * q) := by rw [hcomm]
        _ = iterZ r (iterZ 1 (1 + 2 ^ (r + 1) * q)) := iterZ_add 1 r _
        _ = iterZ r (stepZ (1 + 2 ^ (r + 1) * q)) := rfl
    rw [hsplit]
    rw [hstep, ih (3 * q)]
    have hpow3 : 3 ^ r * (3 * q) = 3 ^ (r + 1) * q := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hpow3]

/-- Cada paso `j < r` dentro de la racha `1 + 2^r * q` es impar. -/
theorem iterZ_odd_run_is_odd (r j q : Nat) (hj : j < r) :
    iterZ j (1 + 2 ^ r * q) % 2 = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, r = j + (d + 1) := ⟨r - j - 1, by omega⟩
  have hrew : 1 + 2 ^ r * q = 1 + 2 ^ j * (2 ^ (d + 1) * q) := by
    rw [hd, Nat.pow_add, Nat.mul_assoc]
  rw [hrew, iterZ_odd_run]
  have hpow : 2 ^ (d + 1) * q = 2 * (2 ^ d * q) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
  rw [hpow]
  have hev : 3 ^ j * (2 * (2 ^ d * q)) = 2 * (3 ^ j * (2 ^ d * q)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ j) 2, Nat.mul_assoc]
  rw [hev]
  omega

/-- Paso temporal descomprimido correspondiente al `m`-ésimo paso par. -/
def evenTime (m w : Nat) : Nat :=
  m + sumR m w

/-- Un solo paso comprimido coincide exactamente con `1 + evenStepR w` pasos de `iterZ`. -/
theorem iterZ_one_even_step (w : Nat) (heven : w % 2 = 0) (hw : w ≥ 2) :
    iterZ (1 + evenStepR w) w = evenStepW w := by
  rw [iterZ_add 1 (evenStepR w)]
  have hfirst : iterZ 1 w = (3 * w) / 2 := by
    change stepZ w = (3 * w) / 2
    unfold stepZ
    rw [ite_eq_left heven]
  rw [hfirst]
  let y := (3 * w) / 2
  let r := evenStepR w
  let q := (y - 1) / 2 ^ r
  have hy_ge : y ≥ 3 := by omega
  have hdvd : 2 ^ r ∣ y - 1 := pow_v2_dvd (y - 1)
  have hy_eq : y = 1 + 2 ^ r * q := by
    have hmul : 2 ^ r * q = y - 1 := Nat.mul_div_cancel' hdvd
    omega
  change iterZ r y = 1 + 3 ^ r * q
  rw [hy_eq]
  exact iterZ_odd_run r q

/-- 44. Coincidencia exacta entre `iterZ` (sin comprimir) e `iterEven` (comprimido)
    en cada tiempo `evenTime m w`. -/
theorem iterZ_evenTime_eq_iterEven (m w : Nat) (heven : w % 2 = 0) (hw : w ≥ 2) :
    iterZ (evenTime m w) w = iterEven m w := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    have htime : evenTime (m + 1) w = evenTime m w + (1 + evenStepR (iterEven m w)) := by
      simp only [evenTime, sumR]
      omega
    rw [htime, iterZ_add, ih]
    exact iterZ_one_even_step (iterEven m w) (iterEven_even m w heven hw) (iterEven_ge2 m w hw)

/-- Evolución exacta de `iterMacroA` en una racha de `r` pasos impares. -/
theorem iterMacroA_add_odd_run (t0 r : Nat)
    (hodd : ∀ j, j < r → iterZ (t0 + j) 12 % 2 = 1) :
    iterMacroA (t0 + r) = iterMacroA t0 - r := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hprev := ih (fun j hj => hodd j (by omega))
    have hr : iterZ (t0 + r) 12 % 2 = 1 := hodd r (by omega)
    have hne : iterZ (t0 + r) 12 % 2 ≠ 0 := by omega
    rw [show t0 + (r + 1) = (t0 + r) + 1 by omega]
    simp only [iterMacroA, ite_eq_right hne, hprev]
    omega

/-- Valor exacto de `iterMacroA` en cada tiempo `evenTime m 12` bajo la cota sobre `sumR`. -/
theorem iterMacroA_evenTime_eq (m : Nat) (hsum : ∀ j, j ≤ m → sumR j 12 ≤ 2 * j) :
    iterMacroA (evenTime m 12) = 2 + 2 * m - sumR m 12 := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    have hprev : iterMacroA (evenTime m 12) = 2 + 2 * m - sumR m 12 :=
      ih (fun j hj => hsum j (by omega))
    have hsm : sumR m 12 ≤ 2 * m := hsum m (by omega)
    have hsm1 : sumR (m + 1) 12 ≤ 2 * (m + 1) := hsum (m + 1) (by omega)
    let wm := iterEven m 12
    have hwm_even : wm % 2 = 0 := iterEven_even m 12 (by omega) (by omega)
    have hwm_ge2 : wm ≥ 2 := iterEven_ge2 m 12 (by omega)
    let r := evenStepR wm
    have ht_eq : iterZ (evenTime m 12) 12 = wm :=
      iterZ_evenTime_eq_iterEven m 12 (by omega) (by omega)
    have hstep_even : iterMacroA (evenTime m 12 + 1) = iterMacroA (evenTime m 12) + 2 := by
      simp only [iterMacroA, ht_eq, ite_eq_left hwm_even]
    have hodd_all : ∀ j, j < r → iterZ (evenTime m 12 + 1 + j) 12 % 2 = 1 := by
      intro j hj
      rw [Nat.add_assoc, iterZ_add (evenTime m 12) (1 + j) 12, ht_eq]
      rw [iterZ_add 1 j wm]
      have hfirst : iterZ 1 wm = (3 * wm) / 2 := by
        change stepZ wm = (3 * wm) / 2
        unfold stepZ
        rw [ite_eq_left hwm_even]
      rw [hfirst]
      let y := (3 * wm) / 2
      let q := (y - 1) / 2 ^ r
      have hdvd : 2 ^ r ∣ y - 1 := pow_v2_dvd (y - 1)
      have hy_eq : y = 1 + 2 ^ r * q := by
        have hmul : 2 ^ r * q = y - 1 := Nat.mul_div_cancel' hdvd
        omega
      change iterZ j y % 2 = 1
      rw [hy_eq]
      exact iterZ_odd_run_is_odd r j q hj
    have htime : evenTime (m + 1) 12 = evenTime m 12 + 1 + r := by
      change (m + 1) + (sumR m 12 + r) = (m + sumR m 12) + 1 + r
      omega
    rw [htime, iterMacroA_add_odd_run (evenTime m 12 + 1) r hodd_all, hstep_even, hprev]
    have hsum_succ : sumR (m + 1) 12 = sumR m 12 + r := rfl
    have hr_le : r ≤ 2 + 2 * m - sumR m 12 + 2 := by omega
    omega

/-- Monotonía de `evenTime`. -/
theorem evenTime_ge_self (m w : Nat) : evenTime m w ≥ m := by
  unfold evenTime
  omega

/-- Si `sumR m 12 ≤ 2 * m` para todo `m`, entonces `iterMacroA t ≥ 2` para todo `t`. -/
theorem iterMacroA_ge2_of_sumR_bound (hsum : ∀ m, sumR m 12 ≤ 2 * m) :
    ∀ t, iterMacroA t ≥ 2 := by
  have exists_interval : ∀ t, ∃ m, evenTime m 12 ≤ t ∧ t < evenTime (m + 1) 12 := by
    intro t
    have aux : ∀ d k, t + 1 - k = d → evenTime k 12 ≤ t →
        ∃ m, evenTime m 12 ≤ t ∧ t < evenTime (m + 1) 12 := by
      intro d
      induction d with
      | zero =>
        intro k hd hk
        have := evenTime_ge_self k 12
        omega
      | succ d ih =>
        intro k hd hk
        by_cases hnext : t < evenTime (k + 1) 12
        · exact ⟨k, hk, hnext⟩
        · exact ih (k + 1) (by omega) (by omega)
    exact aux (t + 1) 0 (by omega) (by simp [evenTime, sumR])
  intro t
  rcases exists_interval t with ⟨m, hlo, hhi⟩
  let j := t - evenTime m 12
  have ht_eq : t = evenTime m 12 + j := by omega
  have ha_m : iterMacroA (evenTime m 12) = 2 + 2 * m - sumR m 12 :=
    iterMacroA_evenTime_eq m (fun i _ => hsum i)
  have hsm : sumR m 12 ≤ 2 * m := hsum m
  have hsm1 : sumR (m + 1) 12 ≤ 2 * (m + 1) := hsum (m + 1)
  cases hj_eq : t - evenTime m 12 with
  | zero =>
    have ht_eq0 : t = evenTime m 12 := by omega
    rw [ht_eq0, ha_m]
    omega
  | succ j' =>
    let wm := iterEven m 12
    have hwm_even : wm % 2 = 0 := iterEven_even m 12 (by omega) (by omega)
    have hwm_ge2 : wm ≥ 2 := iterEven_ge2 m 12 (by omega)
    let r := evenStepR wm
    have hj'_lt : j' < r := by
      have hhi' : t < (m + 1) + (sumR m 12 + r) := hhi
      have hlo' : m + sumR m 12 ≤ t := hlo
      have hj' : t - (m + sumR m 12) = j' + 1 := hj_eq
      omega
    have ht_z : iterZ (evenTime m 12) 12 = wm :=
      iterZ_evenTime_eq_iterEven m 12 (by omega) (by omega)
    have hstep_even : iterMacroA (evenTime m 12 + 1) = iterMacroA (evenTime m 12) + 2 := by
      simp only [iterMacroA, ht_z, ite_eq_left hwm_even]
    have hodd_prefix : ∀ i, i < j' → iterZ (evenTime m 12 + 1 + i) 12 % 2 = 1 := by
      intro i hi
      rw [Nat.add_assoc, iterZ_add (evenTime m 12) (1 + i) 12, ht_z, iterZ_add 1 i wm]
      have hfirst : iterZ 1 wm = (3 * wm) / 2 := by
        change stepZ wm = (3 * wm) / 2
        unfold stepZ
        rw [ite_eq_left hwm_even]
      rw [hfirst]
      let y := (3 * wm) / 2
      let q := (y - 1) / 2 ^ r
      have hdvd : 2 ^ r ∣ y - 1 := pow_v2_dvd (y - 1)
      have hy_eq : y = 1 + 2 ^ r * q := by
        have hmul : 2 ^ r * q = y - 1 := Nat.mul_div_cancel' hdvd
        omega
      change iterZ i y % 2 = 1
      rw [hy_eq]
      exact iterZ_odd_run_is_odd r i q (by omega)
    have hrew : t = evenTime m 12 + 1 + j' := by omega
    rw [hrew, iterMacroA_add_odd_run (evenTime m 12 + 1) j' hodd_prefix, hstep_even, ha_m]
    have hsum_succ : sumR (m + 1) 12 = sumR m 12 + r := rfl
    have hr_le : r ≤ 2 + 2 * m - sumR m 12 + 2 := by omega
    omega

/-- 45. Teorema maestro 3-ádico -> máquina real de 6 estados:
    si `Σ_{j=0}^{m-1} v_3(w_{j+1} - 1) ≤ 2m` para todo `m`,
    entonces Antihydra desde cinta vacía NO PARA en ningún número finito de pasos. -/
theorem antihydra_never_halts_of_sumV3_bound (hbound : ∀ m, sumV3 m 12 ≤ 2 * m) :
    ∀ K, runTM K blankConfig ≠ none := by
  have hsumR : ∀ m, sumR m 12 ≤ 2 * m := by
    intro m
    rw [← sumV3_eq_sumR m 12 (by omega) (by omega)]
    exact hbound m
  have ha_ge2 : ∀ t, iterMacroA t ≥ 2 := iterMacroA_ge2_of_sumR_bound hsumR
  exact antihydra_never_halts_of_conjecture (fun t => by have := ha_ge2 t; omega)


/-!
## Bloque 9: Hipótesis más débil posible — solo exceso `v_3 ≥ 3` en los pasos que restan
-/

/-- Superávit en un paso par (`r ≤ 1` aporta `2 - r`; `r ≥ 2` aporta `0`). -/
def gainStep (r : Nat) : Nat :=
  if r ≤ 2 then 2 - r else 0

/-- Pérdida neta en un paso par (`r ≥ 3` resta `r - 2`; `r ≤ 2` resta `0`). -/
def lossStep (r : Nat) : Nat :=
  if r ≥ 3 then r - 2 else 0

def sumGain : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, w => sumGain m w + gainStep (evenStepR (iterEven m w))

def sumLoss : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, w => sumLoss m w + lossStep (evenStepR (iterEven m w))

def sumGain3 : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, w => sumGain3 m w + gainStep (v3 (iterEven (m + 1) w - 1))

def sumLoss3 : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, w => sumLoss3 m w + lossStep (v3 (iterEven (m + 1) w - 1))

/-- 46. Identidad exacta paso a paso: `r + gainStep r = 2 + lossStep r`. -/
theorem step_gain_loss_eq (r : Nat) : r + gainStep r = 2 + lossStep r := by
  unfold gainStep lossStep
  by_cases h1 : r ≤ 2
  · have h2 : ¬ r ≥ 3 := by omega
    rw [ite_eq_left h1, ite_eq_right h2]
    omega
  · have h2 : r ≥ 3 := by omega
    rw [ite_eq_right h1, ite_eq_left h2]
    omega

/-- Identidad global exacta: `sumR m w + sumGain m w = 2 * m + sumLoss m w`. -/
theorem sumR_add_sumGain (m w : Nat) :
    sumR m w + sumGain m w = 2 * m + sumLoss m w := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    simp only [sumR, sumGain, sumLoss]
    have hstep := step_gain_loss_eq (evenStepR (iterEven m w))
    omega

/-- Equivalencia exacta entre `sumLoss ≤ sumGain + 1` y `sumR ≤ 2 * m + 1`. -/
theorem sumLoss_le_iff_sumR_le_succ (m w : Nat) :
    sumLoss m w ≤ sumGain m w + 1 ↔ sumR m w ≤ 2 * m + 1 := by
  have hid := sumR_add_sumGain m w
  omega

/-- 47. Equivalencia 3-ádica exacta de `sumGain3` y `sumLoss3`. -/
theorem sumGain3_eq_sumGain (m w : Nat) (he : w % 2 = 0) (hw : w ≥ 2) :
    sumGain3 m w = sumGain m w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumGain3, sumGain, iterEven]
    rw [ih, bridge_v3_eq_r (iterEven m w) (iterEven_even m w he hw) (iterEven_ge2 m w hw)]

theorem sumLoss3_eq_sumLoss (m w : Nat) (he : w % 2 = 0) (hw : w ≥ 2) :
    sumLoss3 m w = sumLoss m w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumLoss3, sumLoss, iterEven]
    rw [ih, bridge_v3_eq_r (iterEven m w) (iterEven_even m w he hw) (iterEven_ge2 m w hw)]

/-- 48. Reducción a los pasos perdedores (`r_k ≥ 3`):
    en todo paso con `r_k ≤ 2`, la cota `sumLoss ≤ sumGain + 1` se preserva gratis. -/
theorem sumLoss_le_of_only_ge3 (w : Nat)
    (h : ∀ k, evenStepR (iterEven k w) ≥ 3 → sumLoss (k + 1) w ≤ sumGain (k + 1) w + 1) :
    ∀ m, sumLoss m w ≤ sumGain m w + 1 := by
  intro m
  induction m with
  | zero =>
    simp [sumLoss, sumGain]
  | succ k ih =>
    by_cases hge : evenStepR (iterEven k w) ≥ 3
    · exact h k hge
    · simp only [sumLoss, sumGain]
      have hloss0 : lossStep (evenStepR (iterEven k w)) = 0 := by
        unfold lossStep
        rw [ite_eq_right hge]
      rw [hloss0]
      omega

/-- Versión relajada de `iterMacroA_evenTime_eq`: basta `sumR j 12 ≤ 2 * j + 1`. -/
theorem iterMacroA_evenTime_eq_succ (m : Nat) (hsum : ∀ j, j ≤ m → sumR j 12 ≤ 2 * j + 1) :
    iterMacroA (evenTime m 12) = 2 + 2 * m - sumR m 12 := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    have hprev : iterMacroA (evenTime m 12) = 2 + 2 * m - sumR m 12 :=
      ih (fun j hj => hsum j (by omega))
    have hsm : sumR m 12 ≤ 2 * m + 1 := hsum m (by omega)
    have hsm1 : sumR (m + 1) 12 ≤ 2 * (m + 1) + 1 := hsum (m + 1) (by omega)
    let wm := iterEven m 12
    have hwm_even : wm % 2 = 0 := iterEven_even m 12 (by omega) (by omega)
    have hwm_ge2 : wm ≥ 2 := iterEven_ge2 m 12 (by omega)
    let r := evenStepR wm
    have ht_eq : iterZ (evenTime m 12) 12 = wm :=
      iterZ_evenTime_eq_iterEven m 12 (by omega) (by omega)
    have hstep_even : iterMacroA (evenTime m 12 + 1) = iterMacroA (evenTime m 12) + 2 := by
      simp only [iterMacroA, ht_eq, ite_eq_left hwm_even]
    have hodd_all : ∀ j, j < r → iterZ (evenTime m 12 + 1 + j) 12 % 2 = 1 := by
      intro j hj
      rw [Nat.add_assoc, iterZ_add (evenTime m 12) (1 + j) 12, ht_eq, iterZ_add 1 j wm]
      have hfirst : iterZ 1 wm = (3 * wm) / 2 := by
        change stepZ wm = (3 * wm) / 2
        unfold stepZ
        rw [ite_eq_left hwm_even]
      rw [hfirst]
      let y := (3 * wm) / 2
      let q := (y - 1) / 2 ^ r
      have hdvd : 2 ^ r ∣ y - 1 := pow_v2_dvd (y - 1)
      have hy_eq : y = 1 + 2 ^ r * q := by
        have hmul : 2 ^ r * q = y - 1 := Nat.mul_div_cancel' hdvd
        omega
      change iterZ j y % 2 = 1
      rw [hy_eq]
      exact iterZ_odd_run_is_odd r j q hj
    have htime : evenTime (m + 1) 12 = evenTime m 12 + 1 + r := by
      change (m + 1) + (sumR m 12 + r) = (m + sumR m 12) + 1 + r
      omega
    rw [htime, iterMacroA_add_odd_run (evenTime m 12 + 1) r hodd_all, hstep_even, hprev]
    have hsum_succ : sumR (m + 1) 12 = sumR m 12 + r := rfl
    have hr_le : r ≤ 2 + 2 * m - sumR m 12 + 2 := by omega
    omega

/-- 49. Si `sumR m 12 ≤ 2 * m + 1` para todo `m`, entonces `iterMacroA t ≥ 1` para todo `t`. -/
theorem iterMacroA_ge1_of_sumR_le_succ (hsum : ∀ m, sumR m 12 ≤ 2 * m + 1) :
    ∀ t, iterMacroA t ≥ 1 := by
  have exists_interval : ∀ t, ∃ m, evenTime m 12 ≤ t ∧ t < evenTime (m + 1) 12 := by
    intro t
    have aux : ∀ d k, t + 1 - k = d → evenTime k 12 ≤ t →
        ∃ m, evenTime m 12 ≤ t ∧ t < evenTime (m + 1) 12 := by
      intro d
      induction d with
      | zero =>
        intro k hd hk
        have := evenTime_ge_self k 12
        omega
      | succ d ih =>
        intro k hd hk
        by_cases hnext : t < evenTime (k + 1) 12
        · exact ⟨k, hk, hnext⟩
        · exact ih (k + 1) (by omega) (by omega)
    exact aux (t + 1) 0 (by omega) (by simp [evenTime, sumR])
  intro t
  rcases exists_interval t with ⟨m, hlo, hhi⟩
  have ha_m : iterMacroA (evenTime m 12) = 2 + 2 * m - sumR m 12 :=
    iterMacroA_evenTime_eq_succ m (fun i _ => hsum i)
  have hsm : sumR m 12 ≤ 2 * m + 1 := hsum m
  have hsm1 : sumR (m + 1) 12 ≤ 2 * (m + 1) + 1 := hsum (m + 1)
  cases hj_eq : t - evenTime m 12 with
  | zero =>
    have ht_eq0 : t = evenTime m 12 := by omega
    rw [ht_eq0, ha_m]
    omega
  | succ j' =>
    let wm := iterEven m 12
    have hwm_even : wm % 2 = 0 := iterEven_even m 12 (by omega) (by omega)
    have hwm_ge2 : wm ≥ 2 := iterEven_ge2 m 12 (by omega)
    let r := evenStepR wm
    have hj'_lt : j' < r := by
      have hhi' : t < (m + 1) + (sumR m 12 + r) := hhi
      have hlo' : m + sumR m 12 ≤ t := hlo
      have hj' : t - (m + sumR m 12) = j' + 1 := hj_eq
      omega
    have ht_z : iterZ (evenTime m 12) 12 = wm :=
      iterZ_evenTime_eq_iterEven m 12 (by omega) (by omega)
    have hstep_even : iterMacroA (evenTime m 12 + 1) = iterMacroA (evenTime m 12) + 2 := by
      simp only [iterMacroA, ht_z, ite_eq_left hwm_even]
    have hodd_prefix : ∀ i, i < j' → iterZ (evenTime m 12 + 1 + i) 12 % 2 = 1 := by
      intro i hi
      rw [Nat.add_assoc, iterZ_add (evenTime m 12) (1 + i) 12, ht_z, iterZ_add 1 i wm]
      have hfirst : iterZ 1 wm = (3 * wm) / 2 := by
        change stepZ wm = (3 * wm) / 2
        unfold stepZ
        rw [ite_eq_left hwm_even]
      rw [hfirst]
      let y := (3 * wm) / 2
      let q := (y - 1) / 2 ^ r
      have hdvd : 2 ^ r ∣ y - 1 := pow_v2_dvd (y - 1)
      have hy_eq : y = 1 + 2 ^ r * q := by
        have hmul : 2 ^ r * q = y - 1 := Nat.mul_div_cancel' hdvd
        omega
      change iterZ i y % 2 = 1
      rw [hy_eq]
      exact iterZ_odd_run_is_odd r i q (by omega)
    have hrew : t = evenTime m 12 + 1 + j' := by omega
    rw [hrew, iterMacroA_add_odd_run (evenTime m 12 + 1) j' hodd_prefix, hstep_even, ha_m]
    have hsum_succ : sumR (m + 1) 12 = sumR m 12 + r := rfl
    have hr_le : r ≤ 2 + 2 * m - sumR m 12 + 2 := by omega
    omega

/-- 50. Teorema más afilado del archivo:
    basta comprobar `sumLoss3 (k + 1) 12 ≤ sumGain3 (k + 1) 12 + 1` únicamente en
    los pasos donde `v_3(w_{k+1} - 1) ≥ 3` para que Antihydra desde cinta vacía NO pare jamás. -/
theorem antihydra_never_halts_of_v3_excess_at_ge3
    (h : ∀ k, v3 (iterEven (k + 1) 12 - 1) ≥ 3 →
      sumLoss3 (k + 1) 12 ≤ sumGain3 (k + 1) 12 + 1) :
    ∀ K, runTM K blankConfig ≠ none := by
  have hloss : ∀ k, evenStepR (iterEven k 12) ≥ 3 →
      sumLoss (k + 1) 12 ≤ sumGain (k + 1) 12 + 1 := by
    intro k hk
    have hbr : v3 (iterEven (k + 1) 12 - 1) = evenStepR (iterEven k 12) := by
      change v3 (evenStepW (iterEven k 12) - 1) = evenStepR (iterEven k 12)
      exact bridge_v3_eq_r (iterEven k 12) (iterEven_even k 12 (by omega) (by omega))
        (iterEven_ge2 k 12 (by omega))
    have h3 := h k (by rw [hbr]; exact hk)
    rw [sumLoss3_eq_sumLoss (k + 1) 12 (by omega) (by omega),
        sumGain3_eq_sumGain (k + 1) 12 (by omega) (by omega)] at h3
    exact h3
  have hall_loss : ∀ m, sumLoss m 12 ≤ sumGain m 12 + 1 :=
    sumLoss_le_of_only_ge3 12 hloss
  have hall_sumR : ∀ m, sumR m 12 ≤ 2 * m + 1 :=
    fun m => (sumLoss_le_iff_sumR_le_succ m 12).mp (hall_loss m)
  exact antihydra_never_halts_of_conjecture (iterMacroA_ge1_of_sumR_le_succ hall_sumR)

end Antihydra