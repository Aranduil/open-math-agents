import OMAStatements.S_oeis_a161622

/-!
A161622 via an unweighted fourth moment. Unlike the theta approach
in #257751, this uses only integer prime counts. H1 is a two-interval
lower bound of order n^(7/8). H2 asks for a cumulative fourth moment
of order at most N^3. Both estimates remain open.

H3 is proved here: a single summand costs at most the full budget,
so the eighth power of the discrepancy divided by the eighth power
of the total mass is at most 1/n. We keep the factor of two in the
ratio error. No independence or distribution assumption is used.
-/

namespace OMA.R_oeis_a161622_R2
open Filter Finset OMA.S_oeis_a161622

noncomputable section

def H1 : Prop :=
  let blockCount := fun n : ℕ =>
    ((Nat.primeCounting ((n+1)^2) - Nat.primeCounting (n^2) : ℕ) : ℝ)
  ∀ᶠ n : ℕ in atTop, (n : ℝ)^7 ≤ (blockCount n + blockCount (n+1))^8

def H2 : Prop :=
  let blockCount := fun n : ℕ =>
    ((Nat.primeCounting ((n+1)^2) - Nat.primeCounting (n^2) : ℕ) : ℝ)
  ∀ᶠ N : ℕ in atTop, ∑ n ∈ range (N+1), (blockCount n - blockCount (n+1))^4 ≤ (N : ℝ)^3

def H3 : Prop :=
  ∀ (a : ℕ → ℝ) (N : ℕ), 0 < N →
    (N : ℝ)^7 ≤ (a N + a (N+1))^8 →
    (∑ n ∈ range (N+1), (a n - a (n+1))^4) ≤ (N : ℝ)^3 →
    (N : ℝ) * (2 * |a N / (a N + a (N+1)) - 1/2|)^8 ≤ 1

theorem H3_holds : H3 := by
  intro a N pos mass budget
  have hn : 0 < (N : ℝ) := by exact_mod_cast pos
  have nz : a N + a (N+1) ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 8 ≠ 0)] at mass
    exact (not_lt_of_ge mass) (by positivity)
  have single : (a N - a (N+1))^4 ≤ (N : ℝ)^3 :=
    (single_le_sum (f := fun n => (a n - a (n+1))^4)
      (fun n _ => by positivity) (mem_range.mpr (Nat.lt_succ_self N))).trans budget
  have alg : 2 * (a N / (a N + a (N+1)) - 1/2) =
      (a N - a (N+1)) / (a N + a (N+1)) := by
    field_simp
    ring
  rw [show (2:ℝ) * |a N / (a N + a (N+1)) - 1/2| =
      |2 * (a N / (a N + a (N+1)) - 1/2)| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)],
      alg, Even.pow_abs (by decide : Even 8), div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < (a N + a (N+1))^8)).mpr
  rw [one_mul]
  refine le_trans ?_ mass
  calc
    _ = (N : ℝ) * ((a N - a (N+1))^4)^2 := by ring
    _ ≤ (N : ℝ) * ((N : ℝ)^3)^2 := by gcongr
    _ = _ := by ring

private theorem ratio (n : ℕ) :
    let blockCount := fun n : ℕ =>
      ((Nat.primeCounting ((n+1)^2) - Nat.primeCounting (n^2) : ℕ) : ℝ)
    R n = blockCount n / (blockCount n + blockCount (n+1)) := by
  have l := Nat.monotone_primeCounting (show n^2 ≤ (n+1)^2 by gcongr; omega)
  have u := Nat.monotone_primeCounting (show (n+1)^2 ≤ (n+2)^2 by gcongr; omega)
  have e : Nat.primeCounting ((n+2)^2) - Nat.primeCounting (n^2) =
      (Nat.primeCounting ((n+1)^2) - Nat.primeCounting (n^2)) +
      (Nat.primeCounting ((n+2)^2) - Nat.primeCounting ((n+1)^2)) := by omega
  dsimp only [R,Rq]
  rw [e]
  push_cast
  rfl

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a161622.main := by
  let blockCount := fun n : ℕ =>
    ((Nat.primeCounting ((n+1)^2) - Nat.primeCounting (n^2) : ℕ) : ℝ)
  intro mass budget transfer
  unfold H1 at mass
  unfold H2 at budget
  refine Metric.tendsto_atTop.mpr ?_
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / (2*ε)^8)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (mass.and budget)
  refine ⟨max L (K+1),fun n hn => ?_⟩
  have big : (K : ℝ) < (n : ℝ) := by exact_mod_cast (show K < n by omega)
  have lt := (div_lt_iff₀ (by positivity : 0 < (2*ε)^8)).mp (hK.trans big)
  obtain ⟨m,b⟩ := hL n (by omega)
  have h := transfer blockCount n (by omega) m b
  rw [Real.dist_eq,ratio]
  change |blockCount n / (blockCount n + blockCount (n+1)) - 1/2| < ε
  by_contra! bad
  apply (not_lt_of_ge h)
  exact lt.trans_le (by gcongr)

end
end OMA.R_oeis_a161622_R2
