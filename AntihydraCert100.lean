/-!
# AntihydraCert100.lean
Certificado autónomo en el kernel de Lean 4 puro (sin Mathlib, sin `sorry`,
sin `native_decide`) para los primeros 100 pasos pares de Antihydra desde `w_0 = 12`:
- Exactamente `iterEven m 12 = w_m` y `evenStepR w_m = r_m` para `m ≤ 100`.
- `sumR 100 12 = 93` y tiempo descomprimido `evenTime 100 12 = 193`.
- `∀ m, m ≤ 100 → sumR m 12 ≤ 2 * m` (por tanto `a_m ≥ 2` en todo el prefijo).
-/

namespace AntihydraCert100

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
  | zero => simp
  | succ r ih =>
    have hpow : p ^ (r + 1) * q = p * (p ^ r * q) := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ r) p, Nat.mul_assoc]
    have hpos : p ^ r * q > 0 := Nat.mul_pos (Nat.pow_pos (by omega)) hq
    rw [hpow, vp_mul_self p (p ^ r * q) hp hpos, ih]
    omega

/-- Lema certificado de 1 línea para evaluar `v2` en el kernel sin `decide`. -/
theorem v2_eq_of_eq (n r q : Nat) (hq : q % 2 = 1) (heq : n = 2 ^ r * q) :
    v2 n = r := by
  have hqpos : q > 0 := by omega
  unfold v2
  rw [heq, vp_pow_mul 2 r q (by omega) hqpos, vp_of_not_dvd 2 q (by omega) (by omega)]
  omega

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

/-- Un paso certificado de `(iterEven m 12, sumR m 12)` a `(iterEven (m+1) 12, sumR (m+1) 12)`. -/
theorem cert_step {m w r q wn sr sr_next : Nat}
    (hw : iterEven m 12 = w)
    (hsr : sumR m 12 = sr)
    (hq_odd : q % 2 = 1)
    (hfac : (3 * w) / 2 - 1 = 2 ^ r * q)
    (hwn : 1 + 3 ^ r * q = wn)
    (hsrn : sr + r = sr_next) :
    iterEven (m + 1) 12 = wn ∧ sumR (m + 1) 12 = sr_next := by
  have hr : v2 ((3 * w) / 2 - 1) = r := v2_eq_of_eq _ r q hq_odd hfac
  constructor
  · change evenStepW (iterEven m 12) = wn
    rw [hw]
    unfold evenStepW
    dsimp only
    rw [hr, hfac, Nat.mul_div_cancel_left q (Nat.pow_pos (by omega))]
    exact hwn
  · change sumR m 12 + evenStepR (iterEven m 12) = sr_next
    rw [hsr, hw]
    unfold evenStepR
    rw [hr]
    exact hsrn

/-- Estado inicial `m = 0`. -/
theorem step_0 : iterEven 0 12 = 12 ∧ sumR 0 12 = 0 := ⟨rfl, rfl⟩

theorem step_1 : iterEven 1 12 = 18 ∧ sumR 1 12 = 0 :=
  cert_step step_0.1 step_0.2 (q := 17) (r := 0) rfl rfl rfl rfl

theorem step_2 : iterEven 2 12 = 40 ∧ sumR 2 12 = 1 :=
  cert_step step_1.1 step_1.2 (q := 13) (r := 1) rfl rfl rfl rfl

theorem step_3 : iterEven 3 12 = 60 ∧ sumR 3 12 = 1 :=
  cert_step step_2.1 step_2.2 (q := 59) (r := 0) rfl rfl rfl rfl

theorem step_4 : iterEven 4 12 = 90 ∧ sumR 4 12 = 1 :=
  cert_step step_3.1 step_3.2 (q := 89) (r := 0) rfl rfl rfl rfl

theorem step_5 : iterEven 5 12 = 202 ∧ sumR 5 12 = 2 :=
  cert_step step_4.1 step_4.2 (q := 67) (r := 1) rfl rfl rfl rfl

theorem step_6 : iterEven 6 12 = 454 ∧ sumR 6 12 = 3 :=
  cert_step step_5.1 step_5.2 (q := 151) (r := 1) rfl rfl rfl rfl

theorem step_7 : iterEven 7 12 = 2296 ∧ sumR 7 12 = 6 :=
  cert_step step_6.1 step_6.2 (q := 85) (r := 3) rfl rfl rfl rfl

theorem step_8 : iterEven 8 12 = 3444 ∧ sumR 8 12 = 6 :=
  cert_step step_7.1 step_7.2 (q := 3443) (r := 0) rfl rfl rfl rfl

theorem step_9 : iterEven 9 12 = 5166 ∧ sumR 9 12 = 6 :=
  cert_step step_8.1 step_8.2 (q := 5165) (r := 0) rfl rfl rfl rfl

theorem step_10 : iterEven 10 12 = 17434 ∧ sumR 10 12 = 8 :=
  cert_step step_9.1 step_9.2 (q := 1937) (r := 2) rfl rfl rfl rfl

theorem step_11 : iterEven 11 12 = 39226 ∧ sumR 11 12 = 9 :=
  cert_step step_10.1 step_10.2 (q := 13075) (r := 1) rfl rfl rfl rfl

theorem step_12 : iterEven 12 12 = 88258 ∧ sumR 12 12 = 10 :=
  cert_step step_11.1 step_11.2 (q := 29419) (r := 1) rfl rfl rfl rfl

theorem step_13 : iterEven 13 12 = 198580 ∧ sumR 13 12 = 11 :=
  cert_step step_12.1 step_12.2 (q := 66193) (r := 1) rfl rfl rfl rfl

theorem step_14 : iterEven 14 12 = 297870 ∧ sumR 14 12 = 11 :=
  cert_step step_13.1 step_13.2 (q := 297869) (r := 0) rfl rfl rfl rfl

theorem step_15 : iterEven 15 12 = 1005310 ∧ sumR 15 12 = 13 :=
  cert_step step_14.1 step_14.2 (q := 111701) (r := 2) rfl rfl rfl rfl

theorem step_16 : iterEven 16 12 = 3392920 ∧ sumR 16 12 = 15 :=
  cert_step step_15.1 step_15.2 (q := 376991) (r := 2) rfl rfl rfl rfl

theorem step_17 : iterEven 17 12 = 5089380 ∧ sumR 17 12 = 15 :=
  cert_step step_16.1 step_16.2 (q := 5089379) (r := 0) rfl rfl rfl rfl

theorem step_18 : iterEven 18 12 = 7634070 ∧ sumR 18 12 = 15 :=
  cert_step step_17.1 step_17.2 (q := 7634069) (r := 0) rfl rfl rfl rfl

theorem step_19 : iterEven 19 12 = 86956822 ∧ sumR 19 12 = 20 :=
  cert_step step_18.1 step_18.2 (q := 357847) (r := 5) rfl rfl rfl rfl

theorem step_20 : iterEven 20 12 = 990492544 ∧ sumR 20 12 = 25 :=
  cert_step step_19.1 step_19.2 (q := 4076101) (r := 5) rfl rfl rfl rfl

theorem step_21 : iterEven 21 12 = 1485738816 ∧ sumR 21 12 = 25 :=
  cert_step step_20.1 step_20.2 (q := 1485738815) (r := 0) rfl rfl rfl rfl

theorem step_22 : iterEven 22 12 = 2228608224 ∧ sumR 22 12 = 25 :=
  cert_step step_21.1 step_21.2 (q := 2228608223) (r := 0) rfl rfl rfl rfl

theorem step_23 : iterEven 23 12 = 3342912336 ∧ sumR 23 12 = 25 :=
  cert_step step_22.1 step_22.2 (q := 3342912335) (r := 0) rfl rfl rfl rfl

theorem step_24 : iterEven 24 12 = 5014368504 ∧ sumR 24 12 = 25 :=
  cert_step step_23.1 step_23.2 (q := 5014368503) (r := 0) rfl rfl rfl rfl

theorem step_25 : iterEven 25 12 = 7521552756 ∧ sumR 25 12 = 25 :=
  cert_step step_24.1 step_24.2 (q := 7521552755) (r := 0) rfl rfl rfl rfl

theorem step_26 : iterEven 26 12 = 11282329134 ∧ sumR 26 12 = 25 :=
  cert_step step_25.1 step_25.2 (q := 11282329133) (r := 0) rfl rfl rfl rfl

theorem step_27 : iterEven 27 12 = 38077860826 ∧ sumR 27 12 = 27 :=
  cert_step step_26.1 step_26.2 (q := 4230873425) (r := 2) rfl rfl rfl rfl

theorem step_28 : iterEven 28 12 = 85675186858 ∧ sumR 28 12 = 28 :=
  cert_step step_27.1 step_27.2 (q := 28558395619) (r := 1) rfl rfl rfl rfl

theorem step_29 : iterEven 29 12 = 192769170430 ∧ sumR 29 12 = 29 :=
  cert_step step_28.1 step_28.2 (q := 64256390143) (r := 1) rfl rfl rfl rfl

theorem step_30 : iterEven 30 12 = 650595950200 ∧ sumR 30 12 = 31 :=
  cert_step step_29.1 step_29.2 (q := 72288438911) (r := 2) rfl rfl rfl rfl

theorem step_31 : iterEven 31 12 = 975893925300 ∧ sumR 31 12 = 31 :=
  cert_step step_30.1 step_30.2 (q := 975893925299) (r := 0) rfl rfl rfl rfl

theorem step_32 : iterEven 32 12 = 1463840887950 ∧ sumR 32 12 = 31 :=
  cert_step step_31.1 step_31.2 (q := 1463840887949) (r := 0) rfl rfl rfl rfl

theorem step_33 : iterEven 33 12 = 4940462996830 ∧ sumR 33 12 = 33 :=
  cert_step step_32.1 step_32.2 (q := 548940332981) (r := 2) rfl rfl rfl rfl

theorem step_34 : iterEven 34 12 = 16674062614300 ∧ sumR 34 12 = 35 :=
  cert_step step_33.1 step_33.2 (q := 1852673623811) (r := 2) rfl rfl rfl rfl

theorem step_35 : iterEven 35 12 = 25011093921450 ∧ sumR 35 12 = 35 :=
  cert_step step_34.1 step_34.2 (q := 25011093921449) (r := 0) rfl rfl rfl rfl

theorem step_36 : iterEven 36 12 = 56274961323262 ∧ sumR 36 12 = 36 :=
  cert_step step_35.1 step_35.2 (q := 18758320441087) (r := 1) rfl rfl rfl rfl

theorem step_37 : iterEven 37 12 = 189927994466008 ∧ sumR 37 12 = 38 :=
  cert_step step_36.1 step_36.2 (q := 21103110496223) (r := 2) rfl rfl rfl rfl

theorem step_38 : iterEven 38 12 = 284891991699012 ∧ sumR 38 12 = 38 :=
  cert_step step_37.1 step_37.2 (q := 284891991699011) (r := 0) rfl rfl rfl rfl

theorem step_39 : iterEven 39 12 = 427337987548518 ∧ sumR 39 12 = 38 :=
  cert_step step_38.1 step_38.2 (q := 427337987548517) (r := 0) rfl rfl rfl rfl

theorem step_40 : iterEven 40 12 = 2163398561964370 ∧ sumR 40 12 = 41 :=
  cert_step step_39.1 step_39.2 (q := 80125872665347) (r := 3) rfl rfl rfl rfl

theorem step_41 : iterEven 41 12 = 4867646764419832 ∧ sumR 41 12 = 42 :=
  cert_step step_40.1 step_40.2 (q := 1622548921473277) (r := 1) rfl rfl rfl rfl

theorem step_42 : iterEven 42 12 = 7301470146629748 ∧ sumR 42 12 = 42 :=
  cert_step step_41.1 step_41.2 (q := 7301470146629747) (r := 0) rfl rfl rfl rfl

theorem step_43 : iterEven 43 12 = 10952205219944622 ∧ sumR 43 12 = 42 :=
  cert_step step_42.1 step_42.2 (q := 10952205219944621) (r := 0) rfl rfl rfl rfl

theorem step_44 : iterEven 44 12 = 36963692617313098 ∧ sumR 44 12 = 44 :=
  cert_step step_43.1 step_43.2 (q := 4107076957479233) (r := 2) rfl rfl rfl rfl

theorem step_45 : iterEven 45 12 = 83168308388954470 ∧ sumR 45 12 = 45 :=
  cert_step step_44.1 step_44.2 (q := 27722769462984823) (r := 1) rfl rfl rfl rfl

theorem step_46 : iterEven 46 12 = 421039561219082002 ∧ sumR 46 12 = 48 :=
  cert_step step_45.1 step_45.2 (q := 15594057822928963) (r := 3) rfl rfl rfl rfl

theorem step_47 : iterEven 47 12 = 947339012742934504 ∧ sumR 47 12 = 49 :=
  cert_step step_46.1 step_46.2 (q := 315779670914311501) (r := 1) rfl rfl rfl rfl

theorem step_48 : iterEven 48 12 = 1421008519114401756 ∧ sumR 48 12 = 49 :=
  cert_step step_47.1 step_47.2 (q := 1421008519114401755) (r := 0) rfl rfl rfl rfl

theorem step_49 : iterEven 49 12 = 2131512778671602634 ∧ sumR 49 12 = 49 :=
  cert_step step_48.1 step_48.2 (q := 2131512778671602633) (r := 0) rfl rfl rfl rfl

theorem step_50 : iterEven 50 12 = 4795903752011105926 ∧ sumR 50 12 = 50 :=
  cert_step step_49.1 step_49.2 (q := 1598634584003701975) (r := 1) rfl rfl rfl rfl

theorem step_51 : iterEven 51 12 = 24279262744556223748 ∧ sumR 51 12 = 53 :=
  cert_step step_50.1 step_50.2 (q := 899231953502082361) (r := 3) rfl rfl rfl rfl

theorem step_52 : iterEven 52 12 = 36418894116834335622 ∧ sumR 52 12 = 53 :=
  cert_step step_51.1 step_51.2 (q := 36418894116834335621) (r := 0) rfl rfl rfl rfl

theorem step_53 : iterEven 53 12 = 184370651466473824084 ∧ sumR 53 12 = 56 :=
  cert_step step_52.1 step_52.2 (q := 6828542646906437929) (r := 3) rfl rfl rfl rfl

theorem step_54 : iterEven 54 12 = 276555977199710736126 ∧ sumR 54 12 = 56 :=
  cert_step step_53.1 step_53.2 (q := 276555977199710736125) (r := 0) rfl rfl rfl rfl

theorem step_55 : iterEven 55 12 = 933376423049023734424 ∧ sumR 55 12 = 58 :=
  cert_step step_54.1 step_54.2 (q := 103708491449891526047) (r := 2) rfl rfl rfl rfl

theorem step_56 : iterEven 56 12 = 1400064634573535601636 ∧ sumR 56 12 = 58 :=
  cert_step step_55.1 step_55.2 (q := 1400064634573535601635) (r := 0) rfl rfl rfl rfl

theorem step_57 : iterEven 57 12 = 2100096951860303402454 ∧ sumR 57 12 = 58 :=
  cert_step step_56.1 step_56.2 (q := 2100096951860303402453) (r := 0) rfl rfl rfl rfl

theorem step_58 : iterEven 58 12 = 35882125263425652665356 ∧ sumR 58 12 = 64 :=
  cert_step step_57.1 step_57.2 (q := 49221022309225860995) (r := 6) rfl rfl rfl rfl

theorem step_59 : iterEven 59 12 = 53823187895138478998034 ∧ sumR 59 12 = 64 :=
  cert_step step_58.1 step_58.2 (q := 53823187895138478998033) (r := 0) rfl rfl rfl rfl

theorem step_60 : iterEven 60 12 = 121102172764061577745576 ∧ sumR 60 12 = 65 :=
  cert_step step_59.1 step_59.2 (q := 40367390921353859248525) (r := 1) rfl rfl rfl rfl

theorem step_61 : iterEven 61 12 = 181653259146092366618364 ∧ sumR 61 12 = 65 :=
  cert_step step_60.1 step_60.2 (q := 181653259146092366618363) (r := 0) rfl rfl rfl rfl

theorem step_62 : iterEven 62 12 = 272479888719138549927546 ∧ sumR 62 12 = 65 :=
  cert_step step_61.1 step_61.2 (q := 272479888719138549927545) (r := 0) rfl rfl rfl rfl

theorem step_63 : iterEven 63 12 = 613079749618061737336978 ∧ sumR 63 12 = 66 :=
  cert_step step_62.1 step_62.2 (q := 204359916539353912445659) (r := 1) rfl rfl rfl rfl

theorem step_64 : iterEven 64 12 = 1379429436640638909008200 ∧ sumR 64 12 = 67 :=
  cert_step step_63.1 step_63.2 (q := 459809812213546303002733) (r := 1) rfl rfl rfl rfl

theorem step_65 : iterEven 65 12 = 2069144154960958363512300 ∧ sumR 65 12 = 67 :=
  cert_step step_64.1 step_64.2 (q := 2069144154960958363512299) (r := 0) rfl rfl rfl rfl

theorem step_66 : iterEven 66 12 = 3103716232441437545268450 ∧ sumR 66 12 = 67 :=
  cert_step step_65.1 step_65.2 (q := 3103716232441437545268449) (r := 0) rfl rfl rfl rfl

theorem step_67 : iterEven 67 12 = 6983361522993234476854012 ∧ sumR 67 12 = 68 :=
  cert_step step_66.1 step_66.2 (q := 2327787174331078158951337) (r := 1) rfl rfl rfl rfl

theorem step_68 : iterEven 68 12 = 10475042284489851715281018 ∧ sumR 68 12 = 68 :=
  cert_step step_67.1 step_67.2 (q := 10475042284489851715281017) (r := 0) rfl rfl rfl rfl

theorem step_69 : iterEven 69 12 = 23568845140102166359382290 ∧ sumR 69 12 = 69 :=
  cert_step step_68.1 step_68.2 (q := 7856281713367388786460763) (r := 1) rfl rfl rfl rfl

theorem step_70 : iterEven 70 12 = 53029901565229874308610152 ∧ sumR 70 12 = 70 :=
  cert_step step_69.1 step_69.2 (q := 17676633855076624769536717) (r := 1) rfl rfl rfl rfl

theorem step_71 : iterEven 71 12 = 79544852347844811462915228 ∧ sumR 71 12 = 70 :=
  cert_step step_70.1 step_70.2 (q := 79544852347844811462915227) (r := 0) rfl rfl rfl rfl

theorem step_72 : iterEven 72 12 = 119317278521767217194372842 ∧ sumR 72 12 = 70 :=
  cert_step step_71.1 step_71.2 (q := 119317278521767217194372841) (r := 0) rfl rfl rfl rfl

theorem step_73 : iterEven 73 12 = 268463876673976238687338894 ∧ sumR 73 12 = 71 :=
  cert_step step_72.1 step_72.2 (q := 89487958891325412895779631) (r := 1) rfl rfl rfl rfl

theorem step_74 : iterEven 74 12 = 906065583774669805569768766 ∧ sumR 74 12 = 73 :=
  cert_step step_73.1 step_73.2 (q := 100673953752741089507752085) (r := 2) rfl rfl rfl rfl

theorem step_75 : iterEven 75 12 = 3057971345239510593797969584 ∧ sumR 75 12 = 75 :=
  cert_step step_74.1 step_74.2 (q := 339774593915501177088663287) (r := 2) rfl rfl rfl rfl

theorem step_76 : iterEven 76 12 = 4586957017859265890696954376 ∧ sumR 76 12 = 75 :=
  cert_step step_75.1 step_75.2 (q := 4586957017859265890696954375) (r := 0) rfl rfl rfl rfl

theorem step_77 : iterEven 77 12 = 6880435526788898836045431564 ∧ sumR 77 12 = 75 :=
  cert_step step_76.1 step_76.2 (q := 6880435526788898836045431563) (r := 0) rfl rfl rfl rfl

theorem step_78 : iterEven 78 12 = 10320653290183348254068147346 ∧ sumR 78 12 = 75 :=
  cert_step step_77.1 step_77.2 (q := 10320653290183348254068147345) (r := 0) rfl rfl rfl rfl

theorem step_79 : iterEven 79 12 = 23221469902912533571653331528 ∧ sumR 79 12 = 76 :=
  cert_step step_78.1 step_78.2 (q := 7740489967637511190551110509) (r := 1) rfl rfl rfl rfl

theorem step_80 : iterEven 80 12 = 34832204854368800357479997292 ∧ sumR 80 12 = 76 :=
  cert_step step_79.1 step_79.2 (q := 34832204854368800357479997291) (r := 0) rfl rfl rfl rfl

theorem step_81 : iterEven 81 12 = 52248307281553200536219995938 ∧ sumR 81 12 = 76 :=
  cert_step step_80.1 step_80.2 (q := 52248307281553200536219995937) (r := 0) rfl rfl rfl rfl

theorem step_82 : iterEven 82 12 = 117558691383494701206494990860 ∧ sumR 82 12 = 77 :=
  cert_step step_81.1 step_81.2 (q := 39186230461164900402164996953) (r := 1) rfl rfl rfl rfl

theorem step_83 : iterEven 83 12 = 176338037075242051809742486290 ∧ sumR 83 12 = 77 :=
  cert_step step_82.1 step_82.2 (q := 176338037075242051809742486289) (r := 0) rfl rfl rfl rfl

theorem step_84 : iterEven 84 12 = 396760583419294616571920594152 ∧ sumR 84 12 = 78 :=
  cert_step step_83.1 step_83.2 (q := 132253527806431538857306864717) (r := 1) rfl rfl rfl rfl

theorem step_85 : iterEven 85 12 = 595140875128941924857880891228 ∧ sumR 85 12 = 78 :=
  cert_step step_84.1 step_84.2 (q := 595140875128941924857880891227) (r := 0) rfl rfl rfl rfl

theorem step_86 : iterEven 86 12 = 892711312693412887286821336842 ∧ sumR 86 12 = 78 :=
  cert_step step_85.1 step_85.2 (q := 892711312693412887286821336841) (r := 0) rfl rfl rfl rfl

theorem step_87 : iterEven 87 12 = 2008600453560178996395348007894 ∧ sumR 87 12 = 79 :=
  cert_step step_86.1 step_86.2 (q := 669533484520059665465116002631) (r := 1) rfl rfl rfl rfl

theorem step_88 : iterEven 88 12 = 34318821812000870821223641353616 ∧ sumR 88 12 = 85 :=
  cert_step step_87.1 step_87.2 (q := 47076573130316695228015968935) (r := 6) rfl rfl rfl rfl

theorem step_89 : iterEven 89 12 = 51478232718001306231835462030424 ∧ sumR 89 12 = 85 :=
  cert_step step_88.1 step_88.2 (q := 51478232718001306231835462030423) (r := 0) rfl rfl rfl rfl

theorem step_90 : iterEven 90 12 = 77217349077001959347753193045636 ∧ sumR 90 12 = 85 :=
  cert_step step_89.1 step_89.2 (q := 77217349077001959347753193045635) (r := 0) rfl rfl rfl rfl

theorem step_91 : iterEven 91 12 = 115826023615502939021629789568454 ∧ sumR 91 12 = 85 :=
  cert_step step_90.1 step_90.2 (q := 115826023615502939021629789568453) (r := 0) rfl rfl rfl rfl

theorem step_92 : iterEven 92 12 = 586369244553483628797000809690296 ∧ sumR 92 12 = 88 :=
  cert_step step_91.1 step_91.2 (q := 21717379427906801066555585544085) (r := 3) rfl rfl rfl rfl

theorem step_93 : iterEven 93 12 = 879553866830225443195501214535444 ∧ sumR 93 12 = 88 :=
  cert_step step_92.1 step_92.2 (q := 879553866830225443195501214535443) (r := 0) rfl rfl rfl rfl

theorem step_94 : iterEven 94 12 = 1319330800245338164793251821803166 ∧ sumR 94 12 = 88 :=
  cert_step step_93.1 step_93.2 (q := 1319330800245338164793251821803165) (r := 0) rfl rfl rfl rfl

theorem step_95 : iterEven 95 12 = 4452741450828016306177224898585684 ∧ sumR 95 12 = 90 :=
  cert_step step_94.1 step_94.2 (q := 494749050092001811797469433176187) (r := 2) rfl rfl rfl rfl

theorem step_96 : iterEven 96 12 = 6679112176242024459265837347878526 ∧ sumR 96 12 = 90 :=
  cert_step step_95.1 step_95.2 (q := 6679112176242024459265837347878525) (r := 0) rfl rfl rfl rfl

theorem step_97 : iterEven 97 12 = 22542003594816832550022201049090024 ∧ sumR 97 12 = 92 :=
  cert_step step_96.1 step_96.2 (q := 2504667066090759172224689005454447) (r := 2) rfl rfl rfl rfl

theorem step_98 : iterEven 98 12 = 33813005392225248825033301573635036 ∧ sumR 98 12 = 92 :=
  cert_step step_97.1 step_97.2 (q := 33813005392225248825033301573635035) (r := 0) rfl rfl rfl rfl

theorem step_99 : iterEven 99 12 = 50719508088337873237549952360452554 ∧ sumR 99 12 = 92 :=
  cert_step step_98.1 step_98.2 (q := 50719508088337873237549952360452553) (r := 0) rfl rfl rfl rfl

theorem step_100 : iterEven 100 12 = 114118893198760214784487392811018246 ∧ sumR 100 12 = 93 :=
  cert_step step_99.1 step_99.2 (q := 38039631066253404928162464270339415) (r := 1) rfl rfl rfl rfl


/-- Resumen del horizonte `m = 100`. -/
theorem cert_100_summary :
    iterEven 100 12 = 114118893198760214784487392811018246 ∧ sumR 100 12 = 93 ∧ 100 + sumR 100 12 = 193 :=
  ⟨step_100.1, step_100.2, by rw [step_100.2]⟩

/-- Certificado completo: `∀ m ≤ 100, sumR m 12 ≤ 2 * m`. -/
theorem antihydra_sumR_le_100 : ∀ m, m ≤ 100 → sumR m 12 ≤ 2 * m
  | 0, _ => by rw [step_0.2]; decide
  | 1, _ => by rw [step_1.2]; decide
  | 2, _ => by rw [step_2.2]; decide
  | 3, _ => by rw [step_3.2]; decide
  | 4, _ => by rw [step_4.2]; decide
  | 5, _ => by rw [step_5.2]; decide
  | 6, _ => by rw [step_6.2]; decide
  | 7, _ => by rw [step_7.2]; decide
  | 8, _ => by rw [step_8.2]; decide
  | 9, _ => by rw [step_9.2]; decide
  | 10, _ => by rw [step_10.2]; decide
  | 11, _ => by rw [step_11.2]; decide
  | 12, _ => by rw [step_12.2]; decide
  | 13, _ => by rw [step_13.2]; decide
  | 14, _ => by rw [step_14.2]; decide
  | 15, _ => by rw [step_15.2]; decide
  | 16, _ => by rw [step_16.2]; decide
  | 17, _ => by rw [step_17.2]; decide
  | 18, _ => by rw [step_18.2]; decide
  | 19, _ => by rw [step_19.2]; decide
  | 20, _ => by rw [step_20.2]; decide
  | 21, _ => by rw [step_21.2]; decide
  | 22, _ => by rw [step_22.2]; decide
  | 23, _ => by rw [step_23.2]; decide
  | 24, _ => by rw [step_24.2]; decide
  | 25, _ => by rw [step_25.2]; decide
  | 26, _ => by rw [step_26.2]; decide
  | 27, _ => by rw [step_27.2]; decide
  | 28, _ => by rw [step_28.2]; decide
  | 29, _ => by rw [step_29.2]; decide
  | 30, _ => by rw [step_30.2]; decide
  | 31, _ => by rw [step_31.2]; decide
  | 32, _ => by rw [step_32.2]; decide
  | 33, _ => by rw [step_33.2]; decide
  | 34, _ => by rw [step_34.2]; decide
  | 35, _ => by rw [step_35.2]; decide
  | 36, _ => by rw [step_36.2]; decide
  | 37, _ => by rw [step_37.2]; decide
  | 38, _ => by rw [step_38.2]; decide
  | 39, _ => by rw [step_39.2]; decide
  | 40, _ => by rw [step_40.2]; decide
  | 41, _ => by rw [step_41.2]; decide
  | 42, _ => by rw [step_42.2]; decide
  | 43, _ => by rw [step_43.2]; decide
  | 44, _ => by rw [step_44.2]; decide
  | 45, _ => by rw [step_45.2]; decide
  | 46, _ => by rw [step_46.2]; decide
  | 47, _ => by rw [step_47.2]; decide
  | 48, _ => by rw [step_48.2]; decide
  | 49, _ => by rw [step_49.2]; decide
  | 50, _ => by rw [step_50.2]; decide
  | 51, _ => by rw [step_51.2]; decide
  | 52, _ => by rw [step_52.2]; decide
  | 53, _ => by rw [step_53.2]; decide
  | 54, _ => by rw [step_54.2]; decide
  | 55, _ => by rw [step_55.2]; decide
  | 56, _ => by rw [step_56.2]; decide
  | 57, _ => by rw [step_57.2]; decide
  | 58, _ => by rw [step_58.2]; decide
  | 59, _ => by rw [step_59.2]; decide
  | 60, _ => by rw [step_60.2]; decide
  | 61, _ => by rw [step_61.2]; decide
  | 62, _ => by rw [step_62.2]; decide
  | 63, _ => by rw [step_63.2]; decide
  | 64, _ => by rw [step_64.2]; decide
  | 65, _ => by rw [step_65.2]; decide
  | 66, _ => by rw [step_66.2]; decide
  | 67, _ => by rw [step_67.2]; decide
  | 68, _ => by rw [step_68.2]; decide
  | 69, _ => by rw [step_69.2]; decide
  | 70, _ => by rw [step_70.2]; decide
  | 71, _ => by rw [step_71.2]; decide
  | 72, _ => by rw [step_72.2]; decide
  | 73, _ => by rw [step_73.2]; decide
  | 74, _ => by rw [step_74.2]; decide
  | 75, _ => by rw [step_75.2]; decide
  | 76, _ => by rw [step_76.2]; decide
  | 77, _ => by rw [step_77.2]; decide
  | 78, _ => by rw [step_78.2]; decide
  | 79, _ => by rw [step_79.2]; decide
  | 80, _ => by rw [step_80.2]; decide
  | 81, _ => by rw [step_81.2]; decide
  | 82, _ => by rw [step_82.2]; decide
  | 83, _ => by rw [step_83.2]; decide
  | 84, _ => by rw [step_84.2]; decide
  | 85, _ => by rw [step_85.2]; decide
  | 86, _ => by rw [step_86.2]; decide
  | 87, _ => by rw [step_87.2]; decide
  | 88, _ => by rw [step_88.2]; decide
  | 89, _ => by rw [step_89.2]; decide
  | 90, _ => by rw [step_90.2]; decide
  | 91, _ => by rw [step_91.2]; decide
  | 92, _ => by rw [step_92.2]; decide
  | 93, _ => by rw [step_93.2]; decide
  | 94, _ => by rw [step_94.2]; decide
  | 95, _ => by rw [step_95.2]; decide
  | 96, _ => by rw [step_96.2]; decide
  | 97, _ => by rw [step_97.2]; decide
  | 98, _ => by rw [step_98.2]; decide
  | 99, _ => by rw [step_99.2]; decide
  | 100, _ => by rw [step_100.2]; decide
  | _ + 101, h => by omega

end AntihydraCert100