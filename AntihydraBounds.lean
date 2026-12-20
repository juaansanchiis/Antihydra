/-!
# AntihydraBounds.lean
Formalización autónoma en Lean 4 puro (sin Mathlib, sin `sorry`) de cotas
incondicionales, leyes modulares exactas `mod 2^(k+1)`, acoplamiento de dos
pasos consecutivos `(r_m, r_{m+1})` y familias infinitas con rachas de ceros
sobre el mapa comprimido de pasos pares de Antihydra.
-/

namespace AntihydraBounds

/-!
## Definiciones base (autónomo, compatible con `Antihydra.lean`)
-/

def vp (p : Nat) (n : Nat) : Nat :=
  if hp : p ≥ 2 then
    if hn : n = 0 then 0
    else if hdiv : n % p = 0 then
      1 + vp p (n / p)
    else 0
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)

def v2 (n : Nat) : Nat := vp 2 n
def v3 (n : Nat) : Nat := vp 3 n

theorem vp_of_not_dvd (p q : Nat) (hp : p ≥ 2) (hnd : q % p ≠ 0) :
    vp p q = 0 := by
  have hq : q ≠ 0 := by intro hz; subst hz; simp at hnd
  rw [vp]
  simp only [hp, ↓reduceDIte, hq, hnd]

theorem vp_mul_self (p k : Nat) (hp : p ≥ 2) (hk : k > 0) :
    vp p (p * k) = 1 + vp p k := by
  have hnz : p * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hmod : (p * k) % p = 0 := Nat.mul_mod_right p k
  rw [vp]
  simp only [hp, ↓reduceDIte, hnz, hmod]
  rw [Nat.mul_div_cancel_left k (by omega)]

theorem vp_pow_mul (p r q : Nat) (hp : p ≥ 2) (hq : q > 0) :
    vp p (p ^ r * q) = r + vp p q := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hpow : p ^ (r + 1) * q = p * (p ^ r * q) := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ r) p, Nat.mul_assoc]
    have hpos : p ^ r * q > 0 := Nat.mul_pos (Nat.pow_pos (by omega)) hq
    rw [hpow, vp_mul_self p (p ^ r * q) hp hpos, ih]
    omega

theorem pow_v2_dvd (n : Nat) : 2 ^ v2 n ∣ n := by
  unfold v2
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, by simp⟩
    · by_cases hdiv : n % 2 = 0
      · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
        have hstep : vp 2 n = 1 + vp 2 (n / 2) := by
          rw [vp]
          simp only [show (2 : Nat) ≥ 2 by omega, ↓reduceDIte, hn, hdiv]
        rw [hstep, Nat.pow_add, Nat.pow_one]
        rcases ih (n / 2) hlt with ⟨k, hk⟩
        have hn_eq : n = 2 * (n / 2) := by omega
        have hmul : 2 * (n / 2) = 2 * 2 ^ vp 2 (n / 2) * k := by
          have hk' : 2 * (n / 2) = 2 * (2 ^ vp 2 (n / 2) * k) := congrArg (2 * ·) hk
          rw [hk', ← Nat.mul_assoc]
        exact ⟨k, hn_eq.trans hmul⟩
      · have hz : vp 2 n = 0 := vp_of_not_dvd 2 n (by omega) hdiv
        rw [hz, Nat.pow_zero]
        exact ⟨n, by simp⟩

theorem div_pow_v2_odd (n : Nat) (hn : n > 0) :
    (n / 2 ^ v2 n) % 2 = 1 := by
  have hdvd : 2 ^ v2 n ∣ n := pow_v2_dvd n
  let q := n / 2 ^ v2 n
  have hmul : 2 ^ v2 n * q = n := Nat.mul_div_cancel' hdvd
  have hqpos : q > 0 := by
    by_cases hz : q = 0
    · rw [hz, Nat.mul_zero] at hmul; omega
    · exact Nat.pos_of_ne_zero hz
  by_cases hqeven : q % 2 = 0
  · rcases Nat.dvd_of_mod_eq_zero hqeven with ⟨k, hk⟩
    have hkpos : k > 0 := by
      by_cases hkz : k = 0
      · rw [hkz, Nat.mul_zero] at hk; omega
      · exact Nat.pos_of_ne_zero hkz
    have hv : v2 n = v2 n + (1 + v2 k) := by
      unfold v2
      calc vp 2 n = vp 2 (2 ^ v2 n * q) := by rw [hmul]
        _ = v2 n + vp 2 q := vp_pow_mul 2 (v2 n) q (by omega) hqpos
        _ = v2 n + vp 2 (2 * k) := by rw [hk]
        _ = v2 n + (1 + vp 2 k) := by rw [vp_mul_self 2 k (by omega) hkpos]
    omega
  · omega

theorem v2_ge_of_pow2_dvd (k n : Nat) (hn : n > 0) (hdvd : 2 ^ k ∣ n) :
    v2 n ≥ k := by
  rcases hdvd with ⟨q, hq⟩
  have hqpos : q > 0 := by
    by_cases hz : q = 0
    · rw [hz, Nat.mul_zero] at hq; omega
    · exact Nat.pos_of_ne_zero hz
  have hv : v2 n = k + v2 q := by
    unfold v2
    rw [hq, vp_pow_mul 2 k q (by omega) hqpos]
  omega

theorem pow2_dvd_of_v2_ge (k n : Nat) (h : v2 n ≥ k) : 2 ^ k ∣ n := by
  have hdvd : 2 ^ v2 n ∣ n := pow_v2_dvd n
  rcases hdvd with ⟨q, hq⟩
  obtain ⟨d, hd⟩ : ∃ d, v2 n = k + d := ⟨v2 n - k, by omega⟩
  exact ⟨2 ^ d * q, by rw [hq, hd, Nat.pow_add, Nat.mul_assoc]⟩

def evenStepR (w : Nat) : Nat :=
  v2 ((3 * w) / 2 - 1)

def evenStepW (w : Nat) : Nat :=
  let y := (3 * w) / 2
  let r := v2 (y - 1)
  1 + 3 ^ r * ((y - 1) / 2 ^ r)

def iterEven : Nat → Nat → Nat
  | 0, w => w
  | m + 1, w => evenStepW (iterEven m w)

def sumR : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, w => sumR m w + evenStepR (iterEven m w)

def sumV3 : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, w => sumV3 m w + v3 (iterEven (m + 1) w - 1)

/-!
## Bloque 1: Leyes exactas módulo `2^(k+1)` y `2^(k+2)` para `evenStepR`
-/

/-- 1. `evenStepR w = 0 ↔ w % 4 = 0` para todo `w ≥ 2` par. -/
theorem evenStepR_eq_zero_iff (w : Nat) (heven : w % 2 = 0) (hw : w ≥ 2) :
    evenStepR w = 0 ↔ w % 4 = 0 := by
  unfold evenStepR v2
  have hy_pos : (3 * w) / 2 - 1 > 0 := by omega
  constructor
  · intro hr0
    by_cases hdiv : ((3 * w) / 2 - 1) % 2 = 0
    · have hge : vp 2 ((3 * w) / 2 - 1) ≥ 1 := by
        have hdvd : 2 ^ 1 ∣ (3 * w) / 2 - 1 := by
          rw [Nat.pow_one]
          exact Nat.dvd_of_mod_eq_zero hdiv
        exact v2_ge_of_pow2_dvd 1 ((3 * w) / 2 - 1) hy_pos hdvd
      omega
    · omega
  · intro hw4
    exact vp_of_not_dvd 2 ((3 * w) / 2 - 1) (by omega) (by omega)

/-- 2. Caracterización modular exacta de `evenStepR w ≥ k`:
    para todo `w ≥ 2` par y `k ≥ 1`, `evenStepR w ≥ k ↔ (3 * w) % 2^(k+1) = 2`. -/
theorem evenStepR_ge_iff_mod (w k : Nat) (heven : w % 2 = 0) (hw : w ≥ 2) (hk : k ≥ 1) :
    evenStepR w ≥ k ↔ (3 * w) % 2 ^ (k + 1) = 2 := by
  have hy_pos : (3 * w) / 2 - 1 > 0 := by omega
  have hpow_ge4 : 2 ^ (k + 1) ≥ 4 := by
    have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact this
  have hpow_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  constructor
  · intro hge
    have hdvd : 2 ^ k ∣ (3 * w) / 2 - 1 := pow2_dvd_of_v2_ge k ((3 * w) / 2 - 1) hge
    rcases hdvd with ⟨q, hq⟩
    have h3w : 3 * w = 2 ^ (k + 1) * q + 2 := by
      have hhalf : 2 * ((3 * w) / 2) = 3 * w := by omega
      have hsub : (3 * w) / 2 = 2 ^ k * q + 1 := by omega
      calc 3 * w = 2 * ((3 * w) / 2) := hhalf.symm
        _ = 2 * (2 ^ k * q + 1) := by rw [hsub]
        _ = (2 * 2 ^ k) * q + 2 := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
        _ = 2 ^ (k + 1) * q + 2 := by rw [← hpow_eq]
    rw [h3w, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · intro hmod
    have hdiv : 3 * w = 2 ^ (k + 1) * (3 * w / 2 ^ (k + 1)) + 2 := by
      have := Nat.div_add_mod (3 * w) (2 ^ (k + 1))
      rw [hmod] at this
      exact this.symm
    have hdvd : 2 ^ k ∣ (3 * w) / 2 - 1 := by
      let q := 3 * w / 2 ^ (k + 1)
      refine ⟨q, ?_⟩
      have hhalf : 2 * ((3 * w) / 2) = 3 * w := by omega
      have hdiv' : 3 * w = 2 * (2 ^ k * q) + 2 := by
        calc 3 * w = 2 ^ (k + 1) * q + 2 := hdiv
          _ = 2 * 2 ^ k * q + 2 := by rw [hpow_eq]
          _ = 2 * (2 ^ k * q) + 2 := by rw [Nat.mul_assoc]
      have h2 : 2 * ((3 * w) / 2) = 2 * (2 ^ k * q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact hhalf.trans hdiv'
      have h1 : (3 * w) / 2 = 2 ^ k * q + 1 := Nat.eq_of_mul_eq_mul_left (by omega) h2
      omega
    exact v2_ge_of_pow2_dvd k ((3 * w) / 2 - 1) hy_pos hdvd

/-- 3. Caracterización modular exacta de `evenStepR w = k`:
    para todo `w ≥ 2` par y `k ≥ 1`, `evenStepR w = k ↔ (3 * w) % 2^(k+2) = 2 + 2^(k+1)`. -/
theorem evenStepR_eq_iff_mod (w k : Nat) (heven : w % 2 = 0) (hw : w ≥ 2) (hk : k ≥ 1) :
    evenStepR w = k ↔ (3 * w) % 2 ^ (k + 2) = 2 + 2 ^ (k + 1) := by
  have hge_k := evenStepR_ge_iff_mod w k heven hw hk
  have hge_k1 := evenStepR_ge_iff_mod w (k + 1) heven hw (by omega)
  have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ (k + 1)) 2]
  have hpow_ge4 : 2 ^ (k + 1) ≥ 4 :=
    show (2 : Nat) ^ 2 ≤ 2 ^ (k + 1) from Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · intro heq
    have hmod_k : (3 * w) % 2 ^ (k + 1) = 2 := hge_k.mp (by omega)
    have hmod_k1 : (3 * w) % 2 ^ (k + 2) ≠ 2 := by
      intro h2
      have := hge_k1.mpr h2
      omega
    let m := (3 * w) / 2 ^ (k + 1)
    have h3w : 3 * w = 2 ^ (k + 1) * m + 2 := by
      have := Nat.div_add_mod (3 * w) (2 ^ (k + 1))
      rw [hmod_k] at this
      exact this.symm
    let m2 := m / 2
    by_cases hm : m % 2 = 0
    · exfalso
      apply hmod_k1
      have hm_eq : m = 2 * m2 := by omega
      have h3w' : 3 * w = 2 ^ (k + 2) * m2 + 2 := by
        calc 3 * w = 2 ^ (k + 1) * m + 2 := h3w
          _ = 2 ^ (k + 1) * (2 * m2) + 2 := by rw [hm_eq]
          _ = (2 * 2 ^ (k + 1)) * m2 + 2 := by rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (k + 1)) 2]
          _ = 2 ^ (k + 2) * m2 + 2 := by rw [← hpow2]
      rw [h3w', Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    · have hm_eq : m = 2 * m2 + 1 := by omega
      have h3w' : 3 * w = 2 ^ (k + 2) * m2 + (2 + 2 ^ (k + 1)) := by
        calc 3 * w = 2 ^ (k + 1) * m + 2 := h3w
          _ = 2 ^ (k + 1) * (2 * m2 + 1) + 2 := by rw [hm_eq]
          _ = 2 ^ (k + 1) * (2 * m2) + 2 ^ (k + 1) + 2 := by rw [Nat.mul_add, Nat.mul_one]
          _ = (2 * 2 ^ (k + 1)) * m2 + (2 + 2 ^ (k + 1)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (k + 1)) 2]; omega
          _ = 2 ^ (k + 2) * m2 + (2 + 2 ^ (k + 1)) := by rw [← hpow2]
      rw [h3w', Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
  · intro hmod
    let m2 := (3 * w) / 2 ^ (k + 2)
    have h3w : 3 * w = 2 ^ (k + 2) * m2 + (2 + 2 ^ (k + 1)) := by
      have := Nat.div_add_mod (3 * w) (2 ^ (k + 2))
      rw [hmod] at this
      exact this.symm
    have hmod_k : (3 * w) % 2 ^ (k + 1) = 2 := by
      have h3w' : 3 * w = 2 ^ (k + 1) * (2 * m2 + 1) + 2 := by
        calc 3 * w = 2 ^ (k + 2) * m2 + (2 + 2 ^ (k + 1)) := h3w
          _ = (2 * 2 ^ (k + 1)) * m2 + (2 + 2 ^ (k + 1)) := by rw [hpow2]
          _ = 2 ^ (k + 1) * (2 * m2) + 2 ^ (k + 1) + 2 := by
              rw [Nat.mul_comm 2 (2 ^ (k + 1)), Nat.mul_assoc]; omega
          _ = 2 ^ (k + 1) * (2 * m2 + 1) + 2 := by rw [Nat.mul_add, Nat.mul_one]
      rw [h3w', Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hge : evenStepR w ≥ k := hge_k.mpr hmod_k
    have hnot_ge : ¬ evenStepR w ≥ k + 1 := by
      intro h1
      have h2 : (3 * w) % 2 ^ (k + 2) = 2 := hge_k1.mp h1
      rw [hmod] at h2
      omega
    omega

/-!
## Bloque 2: Cotas incondicionales de crecimiento y acoplamiento de dos pasos consecutivos
-/

/-- 4. Cota 2-ádica de una racha impar: `2 ^ evenStepR w ≤ 3w/2 - 1`. -/
theorem pow2_r_le (w : Nat) (hw : w ≥ 2) :
    2 ^ evenStepR w ≤ (3 * w) / 2 - 1 := by
  have hy_pos : (3 * w) / 2 - 1 > 0 := by omega
  have hdvd : 2 ^ evenStepR w ∣ (3 * w) / 2 - 1 := pow_v2_dvd ((3 * w) / 2 - 1)
  exact Nat.le_of_dvd hy_pos hdvd

/-- 5. Cota 3-ádica del paso siguiente: `3 ^ evenStepR w ≤ evenStepW w - 1`. -/
theorem pow3_r_le_next (w : Nat) (hw : w ≥ 2) :
    3 ^ evenStepR w ≤ evenStepW w - 1 := by
  unfold evenStepW evenStepR
  dsimp only
  let y := (3 * w) / 2
  let r := v2 (y - 1)
  let q := (y - 1) / 2 ^ r
  have hy_pos : y - 1 > 0 := by omega
  have hqodd : q % 2 = 1 := div_pow_v2_odd (y - 1) hy_pos
  have hqpos : q ≥ 1 := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hqodd)
  have hsub : 1 + 3 ^ r * q - 1 = 3 ^ r * q := Nat.add_sub_cancel_left 1 (3 ^ r * q)
  rw [hsub]
  calc 3 ^ r = 3 ^ r * 1 := (Nat.mul_one (3 ^ r)).symm
    _ ≤ 3 ^ r * q := Nat.mul_le_mul_left (3 ^ r) hqpos

/-- 6. Divisibilidad acoplada en dos pasos consecutivos:
    `2 ^ (evenStepR (evenStepW w) + 1) ∣ 3 * evenStepW w - 2`. -/
theorem next_step_divisibility (w : Nat) (hw : w ≥ 2) :
    2 ^ (evenStepR (evenStepW w) + 1) ∣ 3 * evenStepW w - 2 := by
  have hw_next_ge2 : evenStepW w ≥ 2 := by
    have := pow3_r_le_next w hw
    have h3pos : 3 ^ evenStepR w ≥ 1 := Nat.pow_pos (by omega)
    omega
  have hdvd : 2 ^ evenStepR (evenStepW w) ∣ (3 * evenStepW w) / 2 - 1 :=
    pow_v2_dvd ((3 * evenStepW w) / 2 - 1)
  rcases hdvd with ⟨q, hq⟩
  have hnext_even : evenStepW w % 2 = 0 := by
    unfold evenStepW
    dsimp only
    let y := (3 * w) / 2
    let r := v2 (y - 1)
    let q0 := (y - 1) / 2 ^ r
    have hy_pos : y - 1 > 0 := by omega
    have hqodd : q0 % 2 = 1 := div_pow_v2_odd (y - 1) hy_pos
    have h3odd : 3 ^ r % 2 = 1 := by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    rw [Nat.add_mod, Nat.mul_mod, h3odd, hqodd]
  have heq : 3 * evenStepW w - 2 = 2 * ((3 * evenStepW w) / 2 - 1) := by omega
  rw [heq, hq, Nat.pow_succ, Nat.mul_comm (2 ^ evenStepR (evenStepW w)) 2]
  exact ⟨q, (Nat.mul_assoc 2 (2 ^ evenStepR (evenStepW w)) q).symm⟩

/-- 7. Ley exacta de transición consecutiva (`r_{m+1} ≥ 1`):
    si `y = 3w/2`, `r = v_2(y - 1)` y `q = (y - 1) / 2^r`, entonces
    `evenStepR (evenStepW w) ≥ 1 ↔ (3 ^ (r + 1) * q) % 4 = 3`. -/
theorem consec_r_pos_iff (w : Nat) (hw : w ≥ 2) :
    evenStepR (evenStepW w) ≥ 1 ↔
      (3 ^ (evenStepR w + 1) * (((3 * w) / 2 - 1) / 2 ^ evenStepR w)) % 4 = 3 := by
  let y := (3 * w) / 2
  let r := evenStepR w
  let q := (y - 1) / 2 ^ r
  have hy_pos : y - 1 > 0 := by omega
  have hqodd : q % 2 = 1 := div_pow_v2_odd (y - 1) hy_pos
  have hqpos : q ≥ 1 := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hqodd)
  have hwn_eq : evenStepW w = 1 + 3 ^ r * q := rfl
  have hwn_ge2 : evenStepW w ≥ 2 := by
    have h3pos : 3 ^ r ≥ 1 := Nat.pow_pos (by omega)
    have hmul : 3 ^ r * q ≥ 1 * 1 := Nat.mul_le_mul h3pos hqpos
    rw [hwn_eq]
    omega
  have h3odd : 3 ^ r % 2 = 1 := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have hwn_even : evenStepW w % 2 = 0 := by
    rw [hwn_eq, Nat.add_mod, Nat.mul_mod, h3odd, hqodd]
  have hpow3 : 3 * (3 ^ r * q) = 3 ^ (r + 1) * q := by
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ r) 3, Nat.mul_assoc]
  have h3wn : 3 * evenStepW w = 3 + 3 ^ (r + 1) * q := by
    rw [hwn_eq, Nat.mul_add, Nat.mul_one, hpow3]
  have hge1 := evenStepR_ge_iff_mod (evenStepW w) 1 hwn_even hwn_ge2 (by omega)
  rw [hge1, show (2 : Nat) ^ (1 + 1) = 4 by rfl, h3wn]
  change (3 + 3 ^ (r + 1) * q) % 4 = 2 ↔ (3 ^ (r + 1) * q) % 4 = 3
  omega

/-!
## Bloque 3: Familia infinita con rachas de ceros exactas (`v_2(w) ≥ d + 1`)
-/

/-- 8. Todo múltiplo de 4 produce `evenStepR = 0` y `evenStepW (4k) = 6k`. -/
theorem evenStepR_mul4 (k : Nat) (hk : k ≥ 1) : evenStepR (4 * k) = 0 :=
  (evenStepR_eq_zero_iff (4 * k) (by omega) (by omega)).mpr (by omega)

theorem evenStepW_mul4 (k : Nat) (hk : k ≥ 1) : evenStepW (4 * k) = 6 * k := by
  have hr : v2 ((3 * (4 * k)) / 2 - 1) = 0 := evenStepR_mul4 k hk
  unfold evenStepW
  dsimp only
  rw [hr]
  simp only [Nat.pow_zero, Nat.one_mul, Nat.div_one]
  omega

/-- 9. Fórmula cerrada en la familia `w = 2^(d+1) * m` para todo `j ≤ d`. -/
theorem zero_streak_formula (d j m : Nat) (hm : m ≥ 1) (hj : j ≤ d) :
    iterEven j (2 ^ (d + 1) * m) = 2 ^ (d + 1 - j) * 3 ^ j * m := by
  induction j with
  | zero =>
    simp [iterEven]
  | succ j ih =>
    have hprev := ih (by omega)
    simp only [iterEven, hprev]
    have hexp : d + 1 - j = (d - j) + 2 - 1 := by omega
    have hsplit : 2 ^ (d + 1 - j) * 3 ^ j * m = 4 * (2 ^ (d - j - 1) * 3 ^ j * m) := by
      have hd : d + 1 - j = 2 + (d - j - 1) := by omega
      rw [hd, Nat.pow_add, show (2 : Nat) ^ 2 = 4 by rfl, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    have hk_pos : 2 ^ (d - j - 1) * 3 ^ j * m ≥ 1 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) hm
    rw [hsplit, evenStepW_mul4 _ hk_pos]
    have hres : 6 * (2 ^ (d - j - 1) * 3 ^ j * m) =
        2 ^ (d + 1 - (j + 1)) * 3 ^ (j + 1) * m := by
      have hd2 : d + 1 - (j + 1) = 1 + (d - j - 1) := by omega
      rw [hd2, Nat.pow_add, Nat.pow_one, Nat.pow_succ]
      calc 6 * (2 ^ (d - j - 1) * 3 ^ j * m)
          = (2 * 3) * (2 ^ (d - j - 1) * 3 ^ j * m) := rfl
        _ = 2 * 2 ^ (d - j - 1) * (3 ^ j * 3) * m := by
            rw [Nat.mul_comm (3 ^ j) 3]
            simp only [Nat.mul_assoc]
            rw [Nat.mul_left_comm 3 (2 ^ (d - j - 1))]
    exact hres

/-- 10. En `w = 2^(d+1) * m`, la suma `sumR d w` es exactamente `0`
    (el contador `a` gana `+2d` netos sin ningún paso impar). -/
theorem zero_streak_sumR (d m : Nat) (hm : m ≥ 1) :
    sumR d (2 ^ (d + 1) * m) = 0 := by
  have aux : ∀ j, j ≤ d → sumR j (2 ^ (d + 1) * m) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      rfl
    | succ j ih =>
      intro hj
      simp only [sumR, ih (by omega)]
      rw [zero_streak_formula d j m hm (by omega)]
      have hsplit : 2 ^ (d + 1 - j) * 3 ^ j * m = 4 * (2 ^ (d - j - 1) * 3 ^ j * m) := by
        have hd : d + 1 - j = 2 + (d - j - 1) := by omega
        rw [hd, Nat.pow_add, show (2 : Nat) ^ 2 = 4 by rfl, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      have hk_pos : 2 ^ (d - j - 1) * 3 ^ j * m ≥ 1 :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) hm
      rw [hsplit, evenStepR_mul4 _ hk_pos]
  exact aux d (by omega)

/-- 11. Consecuencia 3-ádica: `sumV3 d (2^(d+1) * m) = 0` para todo `d` y `m ≥ 1`. -/
theorem zero_streak_sumV3 (d m : Nat) (hm : m ≥ 1) :
    sumV3 d (2 ^ (d + 1) * m) = 0 := by
  have aux : ∀ j, j ≤ d → sumV3 j (2 ^ (d + 1) * m) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      rfl
    | succ j ih =>
      intro hj
      simp only [sumV3, ih (by omega)]
      rw [zero_streak_formula d (j + 1) m hm hj]
      have hpow3_ge3 : 3 ^ (j + 1) ≥ 3 := by
        rw [Nat.pow_succ]
        have : 3 ^ j ≥ 1 := Nat.pow_pos (by omega)
        omega
      have hprod_eq : 2 ^ (d + 1 - (j + 1)) * 3 ^ (j + 1) * m =
          3 * (2 ^ (d + 1 - (j + 1)) * 3 ^ j * m) := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ j) 3]
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm (2 ^ (d + 1 - (j + 1))) 3]
      have hpos : 2 ^ (d + 1 - (j + 1)) * 3 ^ j * m ≥ 1 :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) hm
      have hnd : (2 ^ (d + 1 - (j + 1)) * 3 ^ (j + 1) * m - 1) % 3 ≠ 0 := by
        rw [hprod_eq]
        omega
      rw [Nat.zero_add]
      unfold v3
      exact vp_of_not_dvd 3 _ (by omega) hnd
  exact aux d (by omega)

/-!
## Bloque 4: Certificado de prefijo finito para la órbita real de Antihydra (`w_0 = 12`)
-/

theorem v2_of_odd (n : Nat) (h : n % 2 = 1) : v2 n = 0 :=
  vp_of_not_dvd 2 n (by omega) (by omega)

theorem v2_of_even (n : Nat) (hn : n > 0) (h : n % 2 = 0) : v2 n = 1 + v2 (n / 2) := by
  unfold v2
  have heq : n = 2 * (n / 2) := by omega
  have hpos : n / 2 > 0 := by omega
  calc vp 2 n = vp 2 (2 * (n / 2)) := by rw [← heq]
    _ = 1 + vp 2 (n / 2) := vp_mul_self 2 (n / 2) (by omega) hpos

theorem evenStepR_12 : evenStepR 12 = 0 := by unfold evenStepR; exact v2_of_odd 17 (by omega)
theorem evenStepR_18 : evenStepR 18 = 1 := by
  unfold evenStepR
  rw [v2_of_even 26 (by omega) (by omega), v2_of_odd 13 (by omega)]
theorem evenStepR_40 : evenStepR 40 = 0 := by unfold evenStepR; exact v2_of_odd 59 (by omega)
theorem evenStepR_60 : evenStepR 60 = 0 := by unfold evenStepR; exact v2_of_odd 89 (by omega)
theorem evenStepR_90 : evenStepR 90 = 1 := by
  unfold evenStepR
  rw [v2_of_even 134 (by omega) (by omega), v2_of_odd 67 (by omega)]
theorem evenStepR_202 : evenStepR 202 = 1 := by
  unfold evenStepR
  rw [v2_of_even 302 (by omega) (by omega), v2_of_odd 151 (by omega)]

/-- Valores exactos de los primeros 6 pasos pares de Antihydra (`w_0 = 12`). -/
theorem antihydra_iterEven_1 : iterEven 1 12 = 18 := by
  show evenStepW 12 = 18; unfold evenStepW; dsimp only; rw [v2_of_odd 17 (by omega)]
theorem antihydra_iterEven_2 : iterEven 2 12 = 40 := by
  show evenStepW (iterEven 1 12) = 40; rw [antihydra_iterEven_1]
  unfold evenStepW; dsimp only
  rw [v2_of_even 26 (by omega) (by omega), v2_of_odd 13 (by omega)]
theorem antihydra_iterEven_3 : iterEven 3 12 = 60 := by
  show evenStepW (iterEven 2 12) = 60; rw [antihydra_iterEven_2]
  unfold evenStepW; dsimp only; rw [v2_of_odd 59 (by omega)]
theorem antihydra_iterEven_4 : iterEven 4 12 = 90 := by
  show evenStepW (iterEven 3 12) = 90; rw [antihydra_iterEven_3]
  unfold evenStepW; dsimp only; rw [v2_of_odd 89 (by omega)]
theorem antihydra_iterEven_5 : iterEven 5 12 = 202 := by
  show evenStepW (iterEven 4 12) = 202; rw [antihydra_iterEven_4]
  unfold evenStepW; dsimp only
  rw [v2_of_even 134 (by omega) (by omega), v2_of_odd 67 (by omega)]
theorem antihydra_iterEven_6 : iterEven 6 12 = 454 := by
  show evenStepW (iterEven 5 12) = 454; rw [antihydra_iterEven_5]
  unfold evenStepW; dsimp only
  rw [v2_of_even 302 (by omega) (by omega), v2_of_odd 151 (by omega)]

theorem antihydra_iterEven_0 : iterEven 0 12 = 12 := rfl

/-- 12. Prefijo certificado en el kernel de Lean 4: `sumR m 12 ≤ 2 * m` para `m ≤ 6`. -/
theorem antihydra_sumR_le_prefix : ∀ m, m ≤ 6 → sumR m 12 ≤ 2 * m
  | 0, _ => by simp [sumR]
  | 1, _ => by simp [sumR, antihydra_iterEven_0, evenStepR_12]
  | 2, _ => by simp [sumR, antihydra_iterEven_0, antihydra_iterEven_1, evenStepR_12, evenStepR_18]
  | 3, _ => by simp [sumR, antihydra_iterEven_0, antihydra_iterEven_1, antihydra_iterEven_2, evenStepR_12, evenStepR_18, evenStepR_40]
  | 4, _ => by simp [sumR, antihydra_iterEven_0, antihydra_iterEven_1, antihydra_iterEven_2, antihydra_iterEven_3, evenStepR_12, evenStepR_18, evenStepR_40, evenStepR_60]
  | 5, _ => by simp [sumR, antihydra_iterEven_0, antihydra_iterEven_1, antihydra_iterEven_2, antihydra_iterEven_3, antihydra_iterEven_4, evenStepR_12, evenStepR_18, evenStepR_40, evenStepR_60, evenStepR_90]
  | 6, _ => by simp [sumR, antihydra_iterEven_0, antihydra_iterEven_1, antihydra_iterEven_2, antihydra_iterEven_3, antihydra_iterEven_4, antihydra_iterEven_5, evenStepR_12, evenStepR_18, evenStepR_40, evenStepR_60, evenStepR_90, evenStepR_202]

end AntihydraBounds