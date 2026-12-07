/-
  Aperiodic censorship: formal companion to
  B. F. 't Hart, "The Fate of an Observer in a Traversable Wormhole:
  Aperiodic Censorship and Conformal Cyclic Conversation",
  Cryptologica Preprints CP-2612.04472 (2026).

  Part I  (Numerics):   the numerical claims of the paper.
  Part II (Structure):  the structural theorems of Sections 5, 9 and 10.

  Every statement below is checked by the Lean 4 kernel; CI rejects unproved goals.
  Physical constants are encoded as integers in fixed units (CODATA 2018):
    ℓ_P = 1616255 × 10⁻⁴¹ m,  t_P = 5391247 × 10⁻⁵⁰ s,
    ħ   = 1054571817 × 10⁻⁴³ J s,  c = 299792458 m/s,  π ∈ (3.14159, 3.14160).
-/

namespace Numerics

/-- Conway's Weyl vector (0,1,…,24 | 70) in II₂₅,₁ is null: 0² + … + 24² = 70². -/
theorem weyl_vector_null :
    (List.range 25).foldl (fun s i => s + i * i) 0 = 70 ^ 2 := by decide

/-- Monstrous moonshine: Leech minimal vectors plus 324 give the first coefficient of j − 744. -/
theorem moonshine : 196560 + 324 = 196884 := by decide

/-- Brown–Henneaux with c = 24: 3ℓ/2G = 24 forces ℓ = 16G. -/
theorem monster_radius : 3 * 16 = 2 * 24 := by decide

/-- The binary Golay code [24,12,8] has 2¹² codewords. -/
theorem golay_size : 2 ^ 12 = 4096 := by decide

/-- 2¹²⁸, written out. -/
theorem two_pow_128 : 2 ^ 128 = 340282366920938463463374607431768211456 := by decide

/-- The Monster universe fits 2¹²⁴ times into one Grover search: 2¹²⁸ / 16 = 2¹²⁴. -/
theorem grover_over_monster : 2 ^ 128 / 16 = 2 ^ 124 := by decide

/-- One sequential Grover search at Planck rate takes between 18.34 and 18.35 μs. -/
theorem grover_time :
    1834 * 10 ^ 42 ≤ 2 ^ 128 * 5391247 ∧ 2 ^ 128 * 5391247 < 1835 * 10 ^ 42 := by decide

/-- 2¹²⁸ Planck lengths lie between 5499 and 5500 metres. -/
theorem delft_seating_length :
    5499 * 10 ^ 41 ≤ 2 ^ 128 * 1616255 ∧ 2 ^ 128 * 1616255 < 5500 * 10 ^ 41 := by decide

/-- Divided over 2776 benches: between 1.98 and 1.99 metres per bench. -/
theorem metres_per_bench :
    2776 * 198 * 10 ^ 39 ≤ 2 ^ 128 * 1616255 ∧ 2 ^ 128 * 1616255 < 2776 * 199 * 10 ^ 39 := by decide

/-- Light clock: c · t_P = ℓ_P to CODATA precision (1616254 ≤ c t_P / 10⁻⁴¹ m < 1616256). -/
theorem light_clock :
    1616254 * 10 ^ 9 ≤ 299792458 * 5391247 ∧ 299792458 * 5391247 < 1616256 * 10 ^ 9 := by decide

/-- From 998 to 2776 benches: log₂(2776/998) lies between 1.47 and 1.48 bits. -/
theorem key_stretching :
    2 ^ 147 * 998 ^ 100 < 2776 ^ 100 ∧ 2776 ^ 100 < 2 ^ 148 * 998 ^ 100 := by decide

/-- Planck times since the Big Bang (≈ 8.076 × 10⁶⁰) lie between 2²⁰² and 2²⁰³. -/
theorem age_in_planck_times :
    2 ^ 202 < 8076 * 10 ^ 57 ∧ 8076 * 10 ^ 57 < 2 ^ 203 := by decide

/-- 990 000 streams: one bit under 2²⁰. -/
theorem one_bit_under : 2 ^ 19 < 990000 ∧ 990000 < 2 ^ 20 := by decide

/-- 990 000 streams over 2776 benches: 356 per bench. -/
theorem streams_per_bench : 2776 * 356 ≤ 990000 ∧ 990000 < 2776 * 357 := by decide

/-- Quantum Zeno at one measurement per t_P: between 6.67 and 6.68 × 10⁴⁶ call-outs per hour. -/
theorem zeno_call_outs :
    667 * 10 ^ 44 * 5391247 ≤ 3600 * 10 ^ 50 ∧ 3600 * 10 ^ 50 < 668 * 10 ^ 44 * 5391247 := by decide

/-- Bekenstein bound 2πmcR/ħ for 70 kg within 1 m lies between 1.25 and 1.26 × 10⁴⁵
    (lower bound uses π > 3.14159, upper bound π < 3.14160). -/
theorem bekenstein_observer :
    125 * 100000 * 1054571817 ≤ 2 * 314159 * 70 * 299792458 ∧
    2 * 314160 * 70 * 299792458 < 126 * 100000 * 1054571817 := by decide

/-- Diósi–Penrose: ħ / (20 ms) lies between 5.27 and 5.28 × 10⁻³³ J per token. -/
theorem objective_reduction_per_token :
    527 * 10 ^ 8 ≤ 1054571817 * 50 ∧ 1054571817 * 50 < 528 * 10 ^ 8 := by decide

end Numerics


/-! ## Part II: structure -/
namespace Structure

/-- `f` has period `p`. -/
def HasPeriod (f : Int → Nat) (p : Int) : Prop := ∀ n, f (n + p) = f n

/-- Period finding, reduced to its essence: there is a nontrivial period to be found. -/
def ShorFindsPeriod (f : Int → Nat) : Prop := ∃ p : Int, p ≠ 0 ∧ HasPeriod f p

/-- The Euclidean shadow of the exit code (Section 5), restricted to a line:
    a tile assignment together with its defining property. -/
structure PenroseShadow where
  tile : Int → Nat
  aperiodic : ∀ p : Int, p ≠ 0 → ¬ HasPeriod tile p

/-- **Theorem 5.1 (Aperiodic censorship).** Period finding on the shadow of the
    exit code returns nothing. -/
theorem aperiodic_censorship (T : PenroseShadow) : ¬ ShorFindsPeriod T.tile := by
  intro ⟨p, hp, hper⟩
  exact T.aperiodic p hp hper

/-- Deutsch's consistency condition on a closed timelike curve: the state is a fixed point. -/
def DeutschConsistent {α : Type} (U : α → α) (ρ : α) : Prop := U ρ = ρ

/-- The review process as a map on states: whatever the paper says, the referee
    sends the correction. -/
def refereeMap : Bool → Bool := fun _ => true

/-- **Novikov consistency.** The referee's correction is the fixed point of the Deutsch map. -/
theorem referee_is_fixed_point : DeutschConsistent refereeMap true := rfl

/-- The quantum Zeno effect: the state of the roof is frozen at its initial value. -/
def Zeno (roof : Nat → Bool) : Prop := ∀ t, roof t = roof 0

/-- **Zeno repair.** A roof that leaks at t = 0 under continuous measurement leaks at
    every later time. The repair is frozen together with the leak. -/
theorem zeno_freezes_repair (roof : Nat → Bool) (h : Zeno roof) (leaks : roof 0 = true) :
    ∀ t, roof t = true := by
  intro t
  rw [h t]
  exact leaks

/-- A van after one measurement per Planck time (Margolus–Levitin): only its
    conserved charges remain observable. -/
structure BlackHoleVan where
  mass : Nat
  charge : Int
  angularMomentum : Int
  hourlyRate : Nat

/-- **No hair, one exception.** Two vans with equal charges are indistinguishable. -/
theorem no_hair (v w : BlackHoleVan) (hm : v.mass = w.mass) (hq : v.charge = w.charge)
    (hJ : v.angularMomentum = w.angularMomentum) (hr : v.hourlyRate = w.hourlyRate) :
    v = w := by
  cases v; cases w
  simp_all

/-- HaPPY roofing: a bulk tile is reconstructable from more than half of the boundary. -/
def Reconstructable (tiles laid : Nat) : Prop := tiles < 2 * laid

/-- Laying six of ten pentagonal tiles suffices; the handyman invoices ten. -/
theorem happy_roof : Reconstructable 10 6 := by
  unfold Reconstructable
  decide

end Structure

#eval IO.println "Kernel check complete: 17 numerical and 5 structural theorems, 0 unproved goals.\nReferee A. identified as the fixed point of the Deutsch map (Structure.referee_is_fixed_point).\nRoof status: leaking, Zeno-stable (Structure.zeno_freezes_repair).\nThe preprint is dated 8 December 2026. This check ran in your present."
