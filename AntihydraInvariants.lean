/-
  AntihydraInvariants.lean
  Formalizacion en Lean 4 puro (sin Mathlib, sin sorry, sin native_decide)
  de los invariantes enteros exactos para Antihydra (BB(6)):
    - Bloque 1: Teorema 18.1 (criba incondicional mod 27 / mod 54 / mod 108)
    - Bloque 2: Teoremas 6.1 y 17.2 (Viriales cuadratico y cubico sobre Int)
    - Bloque 3: Teorema 16.3 (Leyes duales de conservacion de Fibonacci sobre Int)
    - Bloque 4: Teoremas 15.1 y 15.2 (Ley de accion acumulada T_N sobre Int)

  Convencion del tratado:
    a_0 = 8, b_0 = 0, T_0 = 11  (equivale a C(0, 4) tras 11 pasos de la MT)
    p_n = a_n mod 2
    a_{n+1} = (3 * a_n - p_n) / 2
    b_{n+1} = b_n + 2 - 3 * p_n
    (Un paso despues, a_1 = 12, b_1 = 2, coincidiendo con z_0 = 12 en Antihydra.lean.)
-/

namespace AntihydraInvariants

/-! ## Definiciones base -/

def pSeq (a : Nat) : Nat := a % 2

def aStep (a : Nat) : Nat := (3 * a - a % 2) / 2

def bStep (b : Int) (p : Nat) : Int := b + 2 - 3 * (p : Int)

def iterA (a0 : Nat) : Nat → Nat
  | 0 => a0
  | n + 1 => aStep (iterA a0 n)

def iterP (a0 : Nat) (n : Nat) : Nat := pSeq (iterA a0 n)

def iterB (a0 : Nat) (b0 : Int) : Nat → Int
  | 0 => b0
  | n + 1 => bStep (iterB a0 b0 n) (iterP a0 n)

def ahA : Nat → Nat := iterA 8
def ahB : Nat → Int := iterB 8 0
def ahP : Nat → Nat := iterP 8

theorem pSeq_le_one (a : Nat) : pSeq a = 0 ∨ pSeq a = 1 := by
  unfold pSeq
  omega

theorem aStep_even (a : Nat) (h : a % 2 = 0) : 2 * aStep a = 3 * a := by
  unfold aStep
  omega

theorem aStep_odd (a : Nat) (h : a % 2 = 1) : 2 * aStep a = 3 * a - 1 := by
  unfold aStep
  omega

theorem bStep_zero (b : Int) : bStep b 0 = b + 2 := by
  unfold bStep
  omega

theorem bStep_one (b : Int) : bStep b 1 = b - 1 := by
  unfold bStep
  omega

/-! ## Bloque 1: Teorema 18.1 (Criba incondicional mod 27 / mod 54 / mod 108) -/

def sumP (a0 : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumP a0 n + iterP a0 n

theorem iterB_balance (a0 : Nat) (b0 : Int) (n : Nat) :
    iterB a0 b0 n + 3 * (sumP a0 n : Int) = b0 + 2 * (n : Int) := by
  induction n with
  | zero =>
    simp [iterB, sumP]
  | succ n ih =>
    simp only [iterB, bStep, sumP]
    omega

theorem halt_step_mod3 (a0 : Nat) (N : Nat) (h : iterB a0 0 N = -1) :
    N % 3 = 1 := by
  have hb := iterB_balance a0 0 N
  rw [h] at hb
  omega

theorem prev_step_forced_0 (a0 : Nat) (n : Nat)
    (hge : iterB a0 0 n ≥ 0) (hnext : iterB a0 0 (n + 1) = -1) :
    iterP a0 n = 1 ∧ iterB a0 0 n = 0 := by
  have hp := pSeq_le_one (iterA a0 n)
  simp only [iterB, bStep] at hnext
  unfold iterP at hnext ⊢
  cases hp with
  | inl h0 =>
    rw [h0] at hnext
    omega
  | inr h1 =>
    rw [h1] at hnext
    exact ⟨h1, by omega⟩

theorem prev_step_forced_1 (a0 : Nat) (n : Nat)
    (hge : iterB a0 0 n ≥ 0) (hnext : iterB a0 0 (n + 1) = 0) :
    iterP a0 n = 1 ∧ iterB a0 0 n = 1 := by
  have hp := pSeq_le_one (iterA a0 n)
  simp only [iterB, bStep] at hnext
  unfold iterP at hnext ⊢
  cases hp with
  | inl h0 =>
    rw [h0] at hnext
    omega
  | inr h1 =>
    rw [h1] at hnext
    exact ⟨h1, by omega⟩

theorem prev_step_forced_2 (a0 : Nat) (n : Nat)
    (hge : iterB a0 0 n ≥ 0) (hnext : iterB a0 0 (n + 1) = 1) :
    iterP a0 n = 1 ∧ iterB a0 0 n = 2 := by
  have hp := pSeq_le_one (iterA a0 n)
  simp only [iterB, bStep] at hnext
  unfold iterP at hnext ⊢
  cases hp with
  | inl h0 =>
    rw [h0] at hnext
    omega
  | inr h1 =>
    rw [h1] at hnext
    exact ⟨h1, by omega⟩

theorem three_odd_steps_mod27 (a : Nat)
    (h0 : pSeq a = 1)
    (h1 : pSeq (aStep a) = 1)
    (h2 : pSeq (aStep (aStep a)) = 1) :
    aStep (aStep (aStep a)) % 27 = 1 := by
  unfold pSeq at h0 h1 h2
  unfold aStep at h1 h2 ⊢
  omega

theorem last_three_steps_forced (a0 N : Nat) (hN : N ≥ 3)
    (hge1 : iterB a0 0 (N - 1) ≥ 0)
    (hge2 : iterB a0 0 (N - 2) ≥ 0)
    (hge3 : iterB a0 0 (N - 3) ≥ 0)
    (hhalt : iterB a0 0 N = -1) :
    (iterP a0 (N - 1) = 1 ∧ iterB a0 0 (N - 1) = 0) ∧
    (iterP a0 (N - 2) = 1 ∧ iterB a0 0 (N - 2) = 1) ∧
    (iterP a0 (N - 3) = 1 ∧ iterB a0 0 (N - 3) = 2) := by
  have h1s : N - 1 + 1 = N := by omega
  have h2s : N - 2 + 1 = N - 1 := by omega
  have h3s : N - 3 + 1 = N - 2 := by omega
  have hf1 : iterP a0 (N - 1) = 1 ∧ iterB a0 0 (N - 1) = 0 := by
    apply prev_step_forced_0 a0 (N - 1) hge1
    rw [h1s]; exact hhalt
  have hf2 : iterP a0 (N - 2) = 1 ∧ iterB a0 0 (N - 2) = 1 := by
    apply prev_step_forced_1 a0 (N - 2) hge2
    rw [h2s]; exact hf1.2
  have hf3 : iterP a0 (N - 3) = 1 ∧ iterB a0 0 (N - 3) = 2 := by
    apply prev_step_forced_2 a0 (N - 3) hge3
    rw [h3s]; exact hf2.2
  exact ⟨hf1, hf2, hf3⟩

theorem thm_18_1_mod27 (a0 N : Nat) (hN : N ≥ 3)
    (hge : ∀ n, n < N → iterB a0 0 n ≥ 0)
    (hhalt : iterB a0 0 N = -1) :
    N % 3 = 1 ∧ iterA a0 N % 27 = 1 := by
  have hmod3 := halt_step_mod3 a0 N hhalt
  have ⟨hf1, hf2, hf3⟩ :=
    last_three_steps_forced a0 N hN
      (hge (N - 1) (by omega))
      (hge (N - 2) (by omega))
      (hge (N - 3) (by omega))
      hhalt
  have hN_eq : N = (N - 3) + 3 := by omega
  have hA1 : iterA a0 (N - 2) = aStep (iterA a0 (N - 3)) := by
    have hs : N - 2 = (N - 3) + 1 := by omega
    rw [hs]; rfl
  have hA2 : iterA a0 (N - 1) = aStep (aStep (iterA a0 (N - 3))) := by
    have hs : N - 1 = (N - 2) + 1 := by omega
    rw [hs]; change aStep (iterA a0 (N - 2)) = _; rw [hA1]
  have hA3 : iterA a0 N = aStep (aStep (aStep (iterA a0 (N - 3)))) := by
    have hs : N = (N - 1) + 1 := by omega
    calc iterA a0 N = iterA a0 ((N - 1) + 1) := by rw [← hs]
      _ = aStep (iterA a0 (N - 1)) := rfl
      _ = aStep (aStep (aStep (iterA a0 (N - 3)))) := by rw [hA2]
  have hp0 : pSeq (iterA a0 (N - 3)) = 1 := hf3.1
  have hp1 : pSeq (aStep (iterA a0 (N - 3))) = 1 := by rw [← hA1]; exact hf2.1
  have hp2 : pSeq (aStep (aStep (iterA a0 (N - 3)))) = 1 := by rw [← hA2]; exact hf1.1
  refine ⟨hmod3, ?_⟩
  rw [hA3]
  exact three_odd_steps_mod27 (iterA a0 (N - 3)) hp0 hp1 hp2

def psi (a0 N : Nat) : Nat := 2 * (iterA a0 N - 1)

theorem thm_18_1_psi_mod54 (a0 N : Nat) (hN : N ≥ 3)
    (hge : ∀ n, n < N → iterB a0 0 n ≥ 0)
    (hhalt : iterB a0 0 N = -1) :
    psi a0 N % 54 = 0 := by
  have ⟨_, hmod27⟩ := thm_18_1_mod27 a0 N hN hge hhalt
  unfold psi
  omega

theorem thm_18_1_psi_mod108_even (a0 N : Nat) (hN : N ≥ 3)
    (hge : ∀ n, n < N → iterB a0 0 n ≥ 0)
    (hhalt : iterB a0 0 N = -1)
    (heven : iterA a0 N % 2 = 0) :
    psi a0 N % 108 = 54 := by
  have ⟨_, hmod27⟩ := thm_18_1_mod27 a0 N hN hge hhalt
  unfold psi
  omega

theorem thm_18_1_psi_mod108_odd (a0 N : Nat) (hN : N ≥ 3)
    (hge : ∀ n, n < N → iterB a0 0 n ≥ 0)
    (hhalt : iterB a0 0 N = -1)
    (hodd : iterA a0 N % 2 = 1) :
    psi a0 N % 108 = 0 := by
  have ⟨_, hmod27⟩ := thm_18_1_mod27 a0 N hN hge hhalt
  unfold psi
  omega

theorem thm_18_1_antihydra (N : Nat) (hN : N ≥ 3)
    (hge : ∀ n, n < N → ahB n ≥ 0)
    (hhalt : ahB N = -1) :
    N % 3 = 1 ∧ ahA N % 27 = 1 ∧ psi 8 N % 54 = 0 := by
  have ⟨h3, h27⟩ := thm_18_1_mod27 8 N hN hge hhalt
  have h54 := thm_18_1_psi_mod54 8 N hN hge hhalt
  exact ⟨h3, h27, h54⟩

/-! ## Bloque 2: Teoremas 6.1 y 17.2 (Viriales cuadratico y cubico) -/

def sumB (a0 : Nat) (b0 : Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumB a0 b0 n + iterB a0 b0 n

def sumBP (a0 : Nat) (b0 : Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumBP a0 b0 n + iterB a0 b0 n * (iterP a0 n : Int)

def sumB2 (a0 : Nat) (b0 : Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumB2 a0 b0 n + iterB a0 b0 n * iterB a0 b0 n

def sumB2P (a0 : Nat) (b0 : Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumB2P a0 b0 n + iterB a0 b0 n * iterB a0 b0 n * (iterP a0 n : Int)

private theorem quad_step_zero (b : Int) :
    6 * (b * 0) = 4 * b + 2 - (b + 2) * ((b + 2) - 1) + b * (b - 1) := by
  have h1 : (b + 2) * ((b + 2) - 1) = b * b + 3 * b + 2 := by
    calc (b + 2) * ((b + 2) - 1) = (b + 2) * (b + 1) := by congr 1; omega
      _ = (b + 2) * b + (b + 2) * 1 := Int.mul_add (b + 2) b 1
      _ = (b * b + 2 * b) + (b + 2) := by rw [Int.add_mul b 2 b, Int.mul_one]
      _ = b * b + 3 * b + 2 := by omega
  have h2 : b * (b - 1) = b * b - b := by
    rw [Int.mul_sub, Int.mul_one]
  rw [h1, h2]
  omega

private theorem quad_step_one (b : Int) :
    6 * (b * 1) = 4 * b + 2 - (b - 1) * ((b - 1) - 1) + b * (b - 1) := by
  have h1 : (b - 1) * ((b - 1) - 1) = b * b - 3 * b + 2 := by
    calc (b - 1) * ((b - 1) - 1) = (b - 1) * (b - 2) := by congr 1; omega
      _ = (b - 1) * b - (b - 1) * 2 := Int.mul_sub (b - 1) b 2
      _ = (b * b - 1 * b) - (b * 2 - 1 * 2) := by rw [Int.sub_mul b 1 b, Int.sub_mul b 1 2]
      _ = b * b - 3 * b + 2 := by omega
  have h2 : b * (b - 1) = b * b - b := by
    rw [Int.mul_sub, Int.mul_one]
  rw [h1, h2]
  omega

theorem thm_6_1_quadratic_virial (a0 : Nat) (b0 : Int) (N : Nat) :
    6 * sumBP a0 b0 N =
      4 * sumB a0 b0 N + 2 * (N : Int) -
      iterB a0 b0 N * (iterB a0 b0 N - 1) + b0 * (b0 - 1) := by
  induction N with
  | zero =>
    simp [sumBP, sumB, iterB]
    omega
  | succ n ih =>
    have hp := pSeq_le_one (iterA a0 n)
    have hstep :
        6 * (iterB a0 b0 n * (iterP a0 n : Int)) =
          4 * iterB a0 b0 n + 2 -
          iterB a0 b0 (n + 1) * (iterB a0 b0 (n + 1) - 1) +
          iterB a0 b0 n * (iterB a0 b0 n - 1) := by
      simp only [iterB, iterP]
      cases hp with
      | inl h0 =>
        rw [h0, bStep_zero]
        exact quad_step_zero (iterB a0 b0 n)
      | inr h1 =>
        rw [h1, bStep_one]
        exact quad_step_one (iterB a0 b0 n)
    simp only [sumBP, sumB]
    omega

theorem thm_6_1_quadratic_virial_ah (N : Nat) :
    6 * sumBP 8 0 N =
      4 * sumB 8 0 N + 2 * (N : Int) - ahB N * (ahB N - 1) := by
  have h := thm_6_1_quadratic_virial 8 0 N
  change 6 * sumBP 8 0 N = 4 * sumB 8 0 N + 2 * (N : Int) - ahB N * (ahB N - 1) + 0 * (0 - 1) at h
  omega

private theorem expand_b2 (b c : Int) :
    (b + c) * (b + c) = b * b + 2 * c * b + c * c := by
  calc (b + c) * (b + c)
      = (b + c) * b + (b + c) * c := Int.mul_add (b + c) b c
    _ = (b * b + c * b) + (b * c + c * c) := by rw [Int.add_mul b c b, Int.add_mul b c c]
    _ = (b * b + c * b) + (c * b + c * c) := by rw [Int.mul_comm b c]
    _ = b * b + 2 * c * b + c * c := by
        rw [Int.mul_assoc 2 c b]
        omega

private theorem expand_cubic_poly (b : Int) :
    b * (2 * b * b - 3 * b - 3) = 2 * (b * b * b) - 3 * (b * b) - 3 * b := by
  rw [Int.mul_sub, Int.mul_sub]
  have h1 : b * (2 * b * b) = 2 * (b * b * b) := by
    calc b * (2 * b * b) = b * (2 * (b * b)) := by rw [Int.mul_assoc]
      _ = 2 * (b * (b * b)) := by rw [Int.mul_left_comm]
      _ = 2 * (b * b * b) := by rw [Int.mul_assoc]
  have h2 : b * (3 * b) = 3 * (b * b) := by rw [Int.mul_left_comm]
  have h3 : b * 3 = 3 * b := Int.mul_comm b 3
  rw [h1, h2, h3]

private theorem expand_b3_shift (b c : Int) :
    (b + c) * (b + c) * (b + c) =
      b * b * b + 3 * c * (b * b) + 3 * (c * c) * b + c * c * c := by
  rw [expand_b2 b c, Int.add_mul, Int.add_mul]
  rw [Int.mul_add, Int.mul_add, Int.mul_add]
  have t1 : b * b * c = c * (b * b) := Int.mul_comm (b * b) c
  have t2 : 2 * c * b * b = 2 * c * (b * b) := by rw [Int.mul_assoc]
  have t3 : 2 * c * b * c = 2 * (c * c) * b := by
    calc 2 * c * b * c = 2 * c * (b * c) := by rw [Int.mul_assoc]
      _ = 2 * c * (c * b) := by rw [Int.mul_comm b c]
      _ = (2 * c * c) * b := by rw [← Int.mul_assoc]
      _ = 2 * (c * c) * b := by rw [Int.mul_assoc 2 c c]
  have t4 : c * c * b = (c * c) * b := rfl
  rw [t1, t2, t3, Int.mul_assoc 2 c (b * b), Int.mul_assoc 3 c (b * b), Int.mul_assoc 2 (c * c) b, Int.mul_assoc 3 (c * c) b]
  omega

private theorem cubic_step_zero (b : Int) :
    18 * (b * b * 0) =
      12 * (b * b + b) - (b + 2) * (2 * (b + 2) * (b + 2) - 3 * (b + 2) - 3) +
      b * (2 * b * b - 3 * b - 3) - 2 := by
  have hc1 := expand_cubic_poly (b + 2)
  have hc0 := expand_cubic_poly b
  have hb2 := expand_b2 b 2
  have hb3 := expand_b3_shift b 2
  rw [hc1, hc0, hb3, hb2]
  omega

private theorem cubic_step_one (b : Int) :
    18 * (b * b * 1) =
      12 * (b * b + b) - (b - 1) * (2 * (b - 1) * (b - 1) - 3 * (b - 1) - 3) +
      b * (2 * b * b - 3 * b - 3) - 2 := by
  have hc1 := expand_cubic_poly (b - 1)
  have hc0 := expand_cubic_poly b
  have hsub : b - 1 = b + (-1) := Int.sub_eq_add_neg
  rw [hc1, hc0, hsub, expand_b3_shift b (-1), expand_b2 b (-1)]
  omega

theorem thm_17_2_cubic_virial (a0 : Nat) (b0 : Int) (N : Nat) :
    18 * sumB2P a0 b0 N =
      12 * (sumB2 a0 b0 N + sumB a0 b0 N) -
      iterB a0 b0 N * (2 * iterB a0 b0 N * iterB a0 b0 N - 3 * iterB a0 b0 N - 3) +
      b0 * (2 * b0 * b0 - 3 * b0 - 3) - 2 * (N : Int) := by
  induction N with
  | zero =>
    simp [sumB2P, sumB2, sumB, iterB]
    omega
  | succ n ih =>
    have hp := pSeq_le_one (iterA a0 n)
    have hstep :
        18 * (iterB a0 b0 n * iterB a0 b0 n * (iterP a0 n : Int)) =
          12 * (iterB a0 b0 n * iterB a0 b0 n + iterB a0 b0 n) -
          iterB a0 b0 (n + 1) * (2 * iterB a0 b0 (n + 1) * iterB a0 b0 (n + 1) - 3 * iterB a0 b0 (n + 1) - 3) +
          iterB a0 b0 n * (2 * iterB a0 b0 n * iterB a0 b0 n - 3 * iterB a0 b0 n - 3) - 2 := by
      simp only [iterB, iterP]
      cases hp with
      | inl h0 =>
        rw [h0, bStep_zero]
        exact cubic_step_zero (iterB a0 b0 n)
      | inr h1 =>
        rw [h1, bStep_one]
        exact cubic_step_one (iterB a0 b0 n)
    simp only [sumB2P, sumB2, sumB]
    omega

theorem thm_17_2_cubic_virial_ah (N : Nat) :
    18 * sumB2P 8 0 N =
      12 * (sumB2 8 0 N + sumB 8 0 N) -
      ahB N * (2 * ahB N * ahB N - 3 * ahB N - 3) - 2 * (N : Int) := by
  have h := thm_17_2_cubic_virial 8 0 N
  change 18 * sumB2P 8 0 N =
    12 * (sumB2 8 0 N + sumB 8 0 N) -
    ahB N * (2 * ahB N * ahB N - 3 * ahB N - 3) +
    0 * (2 * 0 * 0 - 3 * 0 - 3) - 2 * (N : Int) at h
  omega

/-! ## Bloque 3: Teorema 16.3 (Leyes duales de conservacion de Fibonacci) -/

def natFib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => natFib n + natFib (n + 1)

def negOnePow (b : Int) : Int :=
  if b % 2 = 0 then 1 else -1

def fibInt (b : Int) : Int :=
  if b ≥ 0 then
    (natFib b.toNat : Int)
  else
    let k := (-b).toNat
    if k % 2 = 0 then -(natFib k : Int) else (natFib k : Int)

def altFib (b : Int) : Int := negOnePow b * fibInt b
def altFibNext (b : Int) : Int := negOnePow b * fibInt (b + 1)

theorem negOnePow_add_one (b : Int) : negOnePow (b + 1) = -negOnePow b := by
  unfold negOnePow
  by_cases h : b % 2 = 0
  · have h1 : (b + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (b + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem negOnePow_add_two (b : Int) : negOnePow (b + 2) = negOnePow b := by
  rw [show b + 2 = (b + 1) + 1 by omega, negOnePow_add_one, negOnePow_add_one]
  omega

theorem negOnePow_sub_one (b : Int) : negOnePow (b - 1) = -negOnePow b := by
  have h := negOnePow_add_one (b - 1)
  rw [show b - 1 + 1 = b by omega] at h
  omega

theorem fibInt_recurrence (b : Int) : fibInt (b + 2) = fibInt b + fibInt (b + 1) := by
  by_cases h0 : b ≥ 0
  · have h1 : b + 1 ≥ 0 := by omega
    have h2 : b + 2 ≥ 0 := by omega
    have ht1 : (b + 1).toNat = b.toNat + 1 := by omega
    have ht2 : (b + 2).toNat = b.toNat + 2 := by omega
    simp only [fibInt, h0, h1, h2, ite_true, ht1, ht2, natFib]
    omega
  · by_cases hm1 : b = -1
    · subst hm1
      decide
    · by_cases hm2 : b = -2
      · subst hm2
        decide
      · -- b <= -3, so b, b+1, b+2 are all < 0
        have hn0 : ¬ (b ≥ 0) := h0
        have hn1 : ¬ (b + 1 ≥ 0) := by omega
        have hn2 : ¬ (b + 2 ≥ 0) := by omega
        let k := (-b - 2).toNat
        have hk0 : (-b).toNat = k + 2 := by omega
        have hk1 : (-(b + 1)).toNat = k + 1 := by omega
        have hk2 : (-(b + 2)).toNat = k := by omega
        simp only [fibInt, hn0, hn1, hn2, ite_false, hk0, hk1, hk2, natFib]
        by_cases hp : k % 2 = 0
        · have hp1 : (k + 1) % 2 ≠ 0 := by omega
          have hp2 : (k + 2) % 2 = 0 := by omega
          simp only [hp, hp1, hp2, ite_true, ite_false]
          omega
        · have hp1 : (k + 1) % 2 = 0 := by omega
          have hp2 : (k + 2) % 2 ≠ 0 := by omega
          simp only [hp, hp1, hp2, ite_true, ite_false]
          omega

theorem altFib_step_even (b : Int) :
    altFib (b + 2) - altFib b = -negOnePow (b + 1) * fibInt (b + 1) := by
  unfold altFib
  rw [negOnePow_add_two, fibInt_recurrence, negOnePow_add_one]
  rw [Int.mul_add, Int.neg_neg]
  omega

theorem altFib_step_odd (b : Int) :
    altFib (b - 1) - altFib b = negOnePow (b + 1) * fibInt (b + 1) := by
  unfold altFib
  have hrec := fibInt_recurrence (b - 1)
  rw [show b - 1 + 1 = b by omega, show b - 1 + 2 = b + 1 by omega] at hrec
  rw [negOnePow_sub_one, negOnePow_add_one]
  rw [Int.neg_mul, Int.neg_mul]
  have hmul : negOnePow b * (fibInt (b - 1) + fibInt b) = negOnePow b * fibInt (b + 1) := by
    rw [hrec]
  rw [Int.mul_add] at hmul
  omega

theorem altFibNext_step_even (b : Int) :
    altFibNext (b + 2) - altFibNext b = -negOnePow (b + 1) * fibInt (b + 2) := by
  unfold altFibNext
  rw [negOnePow_add_two, show b + 2 + 1 = (b + 1) + 2 by omega, fibInt_recurrence (b + 1), show b + 1 + 1 = b + 2 by omega, negOnePow_add_one]
  rw [Int.mul_add, Int.neg_neg]
  omega

theorem altFibNext_step_odd (b : Int) :
    altFibNext (b - 1) - altFibNext b = negOnePow (b + 1) * fibInt (b + 2) := by
  unfold altFibNext
  have hrec := fibInt_recurrence b
  rw [show b - 1 + 1 = b by omega, negOnePow_sub_one, negOnePow_add_one]
  rw [Int.neg_mul, Int.neg_mul]
  have hmul : negOnePow b * (fibInt b + fibInt (b + 1)) = negOnePow b * fibInt (b + 2) := by
    rw [hrec]
  rw [Int.mul_add] at hmul
  omega

def sumFib1 (a0 : Nat) (b0 : Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
      sumFib1 a0 b0 n +
      (2 * (iterP a0 n : Int) - 1) * negOnePow (iterB a0 b0 n + 1) * fibInt (iterB a0 b0 n + 1)

def sumFib2 (a0 : Nat) (b0 : Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
      sumFib2 a0 b0 n +
      (2 * (iterP a0 n : Int) - 1) * negOnePow (iterB a0 b0 n + 1) * fibInt (iterB a0 b0 n + 2)

theorem thm_16_3_fib_first (a0 : Nat) (b0 : Int) (N : Nat) :
    altFib (iterB a0 b0 N) - altFib b0 = sumFib1 a0 b0 N := by
  induction N with
  | zero =>
    simp [iterB, sumFib1]
  | succ n ih =>
    have hp := pSeq_le_one (iterA a0 n)
    have hstep :
        altFib (iterB a0 b0 (n + 1)) - altFib (iterB a0 b0 n) =
          (2 * (iterP a0 n : Int) - 1) * negOnePow (iterB a0 b0 n + 1) * fibInt (iterB a0 b0 n + 1) := by
      simp only [iterB, iterP]
      cases hp with
      | inl h0 =>
        rw [h0, bStep_zero]
        have he := altFib_step_even (iterB a0 b0 n)
        simpa using he
      | inr h1 =>
        rw [h1, bStep_one]
        have ho := altFib_step_odd (iterB a0 b0 n)
        simpa using ho
    simp only [sumFib1]
    omega

theorem thm_16_3_fib_second (a0 : Nat) (b0 : Int) (N : Nat) :
    altFibNext (iterB a0 b0 N) - altFibNext b0 = sumFib2 a0 b0 N := by
  induction N with
  | zero =>
    simp [iterB, sumFib2]
  | succ n ih =>
    have hp := pSeq_le_one (iterA a0 n)
    have hstep :
        altFibNext (iterB a0 b0 (n + 1)) - altFibNext (iterB a0 b0 n) =
          (2 * (iterP a0 n : Int) - 1) * negOnePow (iterB a0 b0 n + 1) * fibInt (iterB a0 b0 n + 2) := by
      simp only [iterB, iterP]
      cases hp with
      | inl h0 =>
        rw [h0, bStep_zero]
        have he := altFibNext_step_even (iterB a0 b0 n)
        simpa using he
      | inr h1 =>
        rw [h1, bStep_one]
        have ho := altFibNext_step_odd (iterB a0 b0 n)
        simpa using ho
    simp only [sumFib2]
    omega

theorem thm_16_3_fib_first_ah (N : Nat) :
    altFib (ahB N) = sumFib1 8 0 N := by
  have h := thm_16_3_fib_first 8 0 N
  have h0 : altFib 0 = 0 := by decide
  change altFib (ahB N) - altFib 0 = sumFib1 8 0 N at h
  omega

theorem thm_16_3_fib_second_ah (N : Nat) :
    altFibNext (ahB N) - 1 = sumFib2 8 0 N := by
  have h := thm_16_3_fib_second 8 0 N
  have h0 : altFibNext 0 = 1 := by decide
  change altFibNext (ahB N) - altFibNext 0 = sumFib2 8 0 N at h
  rw [h0] at h
  exact h

/-! ## Bloque 4: Teoremas 15.1 y 15.2 (Ley de accion acumulada T_N) -/

def deltaT2 (a : Nat) (b : Int) : Int :=
  2 * (aStep a : Int) * (aStep a : Int) - 3 * (a : Int) * (a : Int) +
  4 * (1 - (pSeq a : Int)) * b - 2 - 11 * (pSeq a : Int)

def deltaT (a : Nat) (b : Int) : Int := deltaT2 a b / 2

theorem deltaT2_even (a : Nat) (b : Int) : deltaT2 a b % 2 = 0 := by
  unfold deltaT2
  have hp := pSeq_le_one a
  cases hp with
  | inl h0 =>
    have ha : (a : Int) % 2 = 0 := by unfold pSeq at h0; omega
    rw [h0]
    have hsq : (a : Int) * (a : Int) % 2 = 0 := by
      have hk : (a : Int) = 2 * ((a : Int) / 2) := by omega
      rw [hk, Int.mul_assoc 2 ((a : Int) / 2) (2 * ((a : Int) / 2))]
      omega
    rw [Int.mul_assoc 2 (aStep a : Int) (aStep a : Int), Int.mul_assoc 3 (a : Int) (a : Int)]
    omega
  | inr h1 =>
    have ha : (a : Int) % 2 = 1 := by unfold pSeq at h1; omega
    rw [h1]
    have hsq : (a : Int) * (a : Int) % 2 = 1 := by
      have hk : (a : Int) = 2 * ((a : Int) / 2) + 1 := by omega
      rw [hk, expand_b2 (2 * ((a : Int) / 2)) 1, Int.mul_assoc 2 ((a : Int) / 2) (2 * ((a : Int) / 2))]
      omega
    rw [Int.mul_assoc 2 (aStep a : Int) (aStep a : Int), Int.mul_assoc 3 (a : Int) (a : Int)]
    omega

theorem thm_15_1_deltaT_exact (a : Nat) (b : Int) :
    2 * deltaT a b = deltaT2 a b := by
  unfold deltaT
  have he := deltaT2_even a b
  omega

def totalT (a0 : Nat) (b0 : Int) (T0 : Int) : Nat → Int
  | 0 => T0
  | n + 1 => totalT a0 b0 T0 n + deltaT (iterA a0 n) (iterB a0 b0 n)

def sumA2 (a0 : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => sumA2 a0 n + (iterA a0 n : Int) * (iterA a0 n : Int)

private theorem action_step_zero (a : Nat) (b : Int) (h : pSeq a = 0) :
    3 * deltaT2 a b + 3 * (a : Int) * (a : Int) - 4 * b =
      6 * (aStep a : Int) * (aStep a : Int) - 6 * (a : Int) * (a : Int) +
      (b + 2) * (2 * (b + 2) + 9) - b * (2 * b + 9) - 32 := by
  unfold deltaT2
  rw [h]
  have h1 : (b + 2) * (2 * (b + 2) + 9) = 2 * (b * b) + 17 * b + 26 := by
    calc (b + 2) * (2 * (b + 2) + 9) = (b + 2) * (2 * b + 13) := by congr 1; omega
      _ = (b + 2) * (2 * b) + (b + 2) * 13 := Int.mul_add (b + 2) (2 * b) 13
      _ = (b * (2 * b) + 2 * (2 * b)) + (b * 13 + 2 * 13) := by rw [Int.add_mul b 2 (2 * b), Int.add_mul b 2 13]
      _ = (2 * (b * b) + 4 * b) + (13 * b + 26) := by
          rw [Int.mul_left_comm b 2 b, Int.mul_comm b 13]
          omega
      _ = 2 * (b * b) + 17 * b + 26 := by omega
  have h0 : b * (2 * b + 9) = 2 * (b * b) + 9 * b := by
    rw [Int.mul_add, Int.mul_left_comm b 2 b, Int.mul_comm b 9]
  rw [h1, h0, Int.mul_assoc 2 (aStep a : Int) (aStep a : Int), Int.mul_assoc 6 (aStep a : Int) (aStep a : Int), Int.mul_assoc 3 (a : Int) (a : Int), Int.mul_assoc 6 (a : Int) (a : Int)]
  omega

private theorem action_step_one (a : Nat) (b : Int) (h : pSeq a = 1) :
    3 * deltaT2 a b + 3 * (a : Int) * (a : Int) - 4 * b =
      6 * (aStep a : Int) * (aStep a : Int) - 6 * (a : Int) * (a : Int) +
      (b - 1) * (2 * (b - 1) + 9) - b * (2 * b + 9) - 32 := by
  unfold deltaT2
  rw [h]
  have h1 : (b - 1) * (2 * (b - 1) + 9) = 2 * (b * b) + 5 * b - 7 := by
    calc (b - 1) * (2 * (b - 1) + 9) = (b - 1) * (2 * b + 7) := by congr 1; omega
      _ = (b - 1) * (2 * b) + (b - 1) * 7 := Int.mul_add (b - 1) (2 * b) 7
      _ = (b * (2 * b) - 1 * (2 * b)) + (b * 7 - 1 * 7) := by rw [Int.sub_mul b 1 (2 * b), Int.sub_mul b 1 7]
      _ = (2 * (b * b) - 2 * b) + (7 * b - 7) := by
          rw [Int.mul_left_comm b 2 b, Int.mul_comm b 7]
          omega
      _ = 2 * (b * b) + 5 * b - 7 := by omega
  have h0 : b * (2 * b + 9) = 2 * (b * b) + 9 * b := by
    rw [Int.mul_add, Int.mul_left_comm b 2 b, Int.mul_comm b 9]
  rw [h1, h0, Int.mul_assoc 2 (aStep a : Int) (aStep a : Int), Int.mul_assoc 6 (aStep a : Int) (aStep a : Int), Int.mul_assoc 3 (a : Int) (a : Int), Int.mul_assoc 6 (a : Int) (a : Int)]
  omega

theorem thm_15_2_action_law (a0 : Nat) (b0 T0 : Int) (N : Nat) :
    6 * totalT a0 b0 T0 N + 3 * sumA2 a0 N - 4 * sumB a0 b0 N =
      6 * (iterA a0 N : Int) * (iterA a0 N : Int) +
      iterB a0 b0 N * (2 * iterB a0 b0 N + 9) - 32 * (N : Int) +
      (6 * T0 - 6 * (a0 : Int) * (a0 : Int) - b0 * (2 * b0 + 9)) := by
  induction N with
  | zero =>
    simp [totalT, sumA2, sumB, iterA, iterB]
    omega
  | succ n ih =>
    have hdt := thm_15_1_deltaT_exact (iterA a0 n) (iterB a0 b0 n)
    have hp := pSeq_le_one (iterA a0 n)
    have hstep :
        3 * deltaT2 (iterA a0 n) (iterB a0 b0 n) +
        3 * (iterA a0 n : Int) * (iterA a0 n : Int) - 4 * iterB a0 b0 n =
          6 * (iterA a0 (n + 1) : Int) * (iterA a0 (n + 1) : Int) -
          6 * (iterA a0 n : Int) * (iterA a0 n : Int) +
          iterB a0 b0 (n + 1) * (2 * iterB a0 b0 (n + 1) + 9) -
          iterB a0 b0 n * (2 * iterB a0 b0 n + 9) - 32 := by
      simp only [iterA, iterB, iterP]
      cases hp with
      | inl h0 =>
        rw [h0, bStep_zero]
        exact action_step_zero (iterA a0 n) (iterB a0 b0 n) h0
      | inr h1 =>
        rw [h1, bStep_one]
        exact action_step_one (iterA a0 n) (iterB a0 b0 n) h1
    simp only [totalT, sumA2, sumB]
    rw [Int.mul_assoc 3 (iterA a0 n : Int) (iterA a0 n : Int)] at hstep
    omega

theorem thm_15_2_action_law_ah (N : Nat) :
    6 * totalT 8 0 11 N + 3 * sumA2 8 N - 4 * sumB 8 0 N =
      6 * (ahA N : Int) * (ahA N : Int) + ahB N * (2 * ahB N + 9) -
      32 * (N : Int) - 318 := by
  have h := thm_15_2_action_law 8 0 11 N
  change 6 * totalT 8 0 11 N + 3 * sumA2 8 N - 4 * sumB 8 0 N =
    6 * (ahA N : Int) * (ahA N : Int) + ahB N * (2 * ahB N + 9) -
    32 * (N : Int) + (6 * 11 - 6 * (8 : Int) * 8 - 0 * (2 * 0 + 9)) at h
  omega

end AntihydraInvariants