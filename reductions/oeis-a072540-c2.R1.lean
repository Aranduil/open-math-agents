import OMAStatements.S_oeis_a072540_c2
import Mathlib

-- Reduction oeis-a072540-c2.R1 of A072540: Numbers that are not differences between successive Ulam numbers (A002858).
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A072540 (corrected version), a phase obstruction to a second representation

Background: S. Steinerberger, A Hidden Signal in the Ulam Sequence,
arXiv:1507.00267, and P. Gibbs, A conjecture for Ulam sequences.
Compare also the phase-bound approach mentioned on the board for
the original A072540. The bounds below are hypotheses, not inferences
from numerical data. We allow a frequency for each finite horizon.

31 survives the two-endpoint test. But if x and x+31 are both late
terms, the phase of x+2 lies strictly between .429 and .521. For
any decomposition of x+2 into two terms the larger one has entered
the central band. Unless one summand is 2 their two phases add to
a number in [.521,1.429], giving a contradiction modulo one.
Thus x+2 is forced by the greedy rule, so the gap cannot be 31.

We construct the infinite sequence and transport the finite certificate
by proving exact agreement on its entire domain. No digit of a
conjectural limiting frequency is used outside the hypotheses.
-/
open OMA.S_oeis_a072540_c2
noncomputable section
private theorem rep_eq {a v : ℕ → ℕ} {n : ℕ} (e : ∀ j < n, a j = v j) (x : ℕ) :
    representations a n x = representations v n x := by
  unfold representations
  congr 1
  apply Finset.filter_congr
  intro q hq
  simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hq
  rw [e q.1 hq.1, e q.2 hq.2]

private theorem rep_one {a : ℕ → ℕ} {n x i j : ℕ}
    (hij : i < j) (hj : j < n) (hs : a i + a j = x)
    (unique : ∀ u v, u < v → v < n → a u + a v = x → u = i ∧ v = j) :
    representations a n x = 1 := by
  unfold representations
  apply Finset.card_eq_one.mpr
  refine ⟨(i,j), ?_⟩
  ext ⟨u,v⟩
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · exact fun h => unique u v h.2.1 h.1.2 h.2.2
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨hij.trans hj,hj⟩,hij,hs⟩

private def greedy (n : ℕ) : ℕ :=
  if h : n < 2 then n+1 else
    let a := fun j => if _h : j < n then greedy j else 0
    sInf {x : ℕ | a (n-1) < x ∧ representations a n x = 1}
termination_by n

private lemma greedy_step (n : ℕ) (hn : 2 ≤ n) :
    greedy n = sInf {x : ℕ | greedy (n-1) < x ∧ representations greedy n x = 1} := by
  conv => lhs; rw [greedy, dif_neg (by omega)]
  dsimp only
  congr 1
  ext x
  have h : ∀ j < n, (if _h : j < n then greedy j else 0) = greedy j := fun j p => dif_pos p
  simp only [Set.mem_ofPred_eq, rep_eq (a:=fun j => if _h : j<n then greedy j else 0)
    (v:=greedy) h x, dif_pos (show n-1<n by omega)]

private theorem chooseGreedy : ∃ a, IsUlamSequence a := by
  have g0 : greedy 0 = 1 := by rw [greedy]; simp
  have g1 : greedy 1 = 2 := by rw [greedy]; simp
  refine ⟨greedy, g0, g1, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have step (j : ℕ) (hj : j+1 < n) : greedy j < greedy (j+1) := by
      by_cases h : j = 0
      · simp [h, g0, g1]
      · exact (ih (j+1) hj (by omega)).1.1
    have mono (u v : ℕ) (hu : u < v) (hv : v < n) : greedy u < greedy v := by
      induction v with
      | zero => omega
      | succ v hv' =>
        by_cases e : u = v
        · exact e ▸ step v hv
        · exact (hv' (by omega) (by omega)).trans (step v hv)
    have pos : 0 < greedy (n-2) := by
      by_cases e : n-2 = 0
      · simp [e,g0]
      · have := mono 0 (n-2) (by omega) (by omega); omega
    have top : representations greedy n (greedy (n-2)+greedy (n-1)) = 1 := by
      apply rep_one (i:=n-2) (j:=n-1) (by omega) (by omega) rfl
      intro u v uv vn ev
      have h1 : u = n-2 ∨ greedy u < greedy (n-2) := by
        by_cases e : u = n-2
        · exact .inl e
        · exact .inr (mono u _ (by omega) (by omega))
      have h2 : v = n-1 ∨ greedy v < greedy (n-1) := by
        by_cases e : v = n-1
        · exact .inl e
        · exact .inr (mono v _ (by omega) (by omega))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> grind
    rw [greedy_step n hn]
    have hnex : {x : ℕ | greedy (n-1) < x ∧ representations greedy n x = 1}.Nonempty :=
      ⟨_, Nat.lt_add_of_pos_left pos, top⟩
    exact ⟨Nat.sInf_mem hnex, fun _ h => Nat.sInf_le h⟩



private lemma obstruct {g : ℕ} {x y t : ℝ} {z : ℤ} (hg : g ∈ conjecturedGaps)
    (hx : 32100 ≤ x ∧ x ≤ 67900) (hy : 32100 ≤ y ∧ y ≤ 67900)
    (ht : 40925 ≤ t) (ht' : t ≤ 40927)
    (eq : y - x = t*g - 100000*z) :
    142900 < x+2*t ∧ x+2*t < 152100 := by
  have avoid (a b : ℕ) (u : (a : ℝ) * 100000 < 40925 * g - 35800)
      (v : (40927 : ℝ) * g + 35800 < (b : ℝ) * 100000) :
      (a : ℤ) < z ∧ z < (b : ℤ) := by
    have h₁ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (g : ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right ht' (show 0 ≤ (g : ℝ) by positivity)
    constructor
    · have r : (a : ℝ) < z := by linarith
      exact_mod_cast r
    · have r : (z : ℝ) < b := by linarith
      exact_mod_cast r
  simp [conjecturedGaps] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  · have := avoid 9 10 (by norm_num) (by norm_num)
    omega
  · have := avoid 10 11 (by norm_num) (by norm_num)
    omega
  · have := avoid 11 12 (by norm_num) (by norm_num)
    omega
  · have h := avoid 12 14 (by norm_num) (by norm_num)
    rw [show z = 13 by omega] at eq
    norm_num at eq
    constructor <;> linarith
  · have := avoid 13 14 (by norm_num) (by norm_num)
    omega

private lemma sumHole {p q r : ℝ} {z : ℤ}
    (hp : 20000 ≤ p ∧ p ≤ 75000) (hq : 32100 ≤ q ∧ q ≤ 67900)
    (hr : 142900 < r ∧ r < 152100) (eq : r - (p+q) = 100000*z) : False := by
  have h1 : (0:ℝ) < z := by linarith
  have h2 : (z:ℝ) < 1 := by linarith
  have a : (0:ℤ) < z := by exact_mod_cast h1
  have b : z < (1:ℤ) := by exact_mod_cast h2
  omega



namespace OMA.R_oeis_a072540_c2_R1

def H1 : Prop :=
  ∀ a, IsUlamSequence a → ∀ N : ℕ,
    ∃ t : ℝ, 40925 ≤ t ∧ t ≤ 40927 ∧
    ∀ i ≤ N, ∃ m : ℤ,
      let r := t * (a i : ℝ) - 100000 * m
      (a i ≠ 2 → 20000 ≤ r ∧ r ≤ 75000) ∧
      (16384 ≤ a i → 32100 ≤ r ∧ r ≤ 67900)

def H2 : Prop :=
  ∃ (v : ℕ → ℕ) (M : ℕ), M ≤ 32769 ∧ 32768 < v M ∧
    v 0 = 1 ∧ v 1 = 2 ∧
    (∀ j ∈ Finset.Icc 2 M, v (j-1) < v j ∧
      representations v j (v j) = 1 ∧
      ∀ x ∈ Finset.Ioo (v (j-1)) (v j), representations v j x ≠ 1) ∧
    ∀ j ∈ Finset.range M, v (j+1) - v j ∉ conjecturedGaps

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072540_c2.main := by
  intro phases finiteCheck
  obtain ⟨a, ha⟩ := chooseGreedy
  refine ⟨a, ha, ?_⟩
  have inc : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases h : i = 0
    · simp [h, ha.1, ha.2.1]
    · exact (ha.2.2 (i+1) (by omega)).1.1
  obtain ⟨v, M, _, high, v0, v1, localStep, gaps⟩ := finiteCheck
  have agree (i : ℕ) : i ≤ M → a i = v i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases small : i < 2
      · interval_cases i
        · exact ha.1.trans v0.symm
        · exact ha.2.1.trans v1.symm
      have ei : ∀ j < i, a j = v j := fun j hj => ih j hj (by omega)
      have ev := rep_eq ei
      specialize localStep i (Finset.mem_Icc.mpr ⟨by omega,hi⟩)
      obtain ⟨step,one,gap⟩ := localStep
      have least := ha.2.2 i (by omega)
      have lt := least.1.1
      rw [ei (i-1) (by omega)] at lt
      apply le_antisymm
      · exact least.2 (show a (i-1) < v i ∧ representations a i (v i) = 1 from
          ⟨by rwa [ei _ (by omega)], (ev _).trans one⟩)
      · by_contra! h
        exact gap (a i) (Finset.mem_Ioo.mpr ⟨lt,h⟩) ((ev _).symm.trans least.1.2)
  intro n hg
  by_cases hn : n < M
  · rw [agree (n+1) hn, agree n hn.le] at hg
    exact gaps n (Finset.mem_range.mpr hn) hg
  have big : 32768 < a n := by
    rw [← agree M le_rfl] at high
    exact high.trans_le (inc.monotone (by omega))
  have hn1 : 1 < n := by
    by_contra! h
    have := inc.monotone h
    rw [ha.2.1] at this
    omega
  obtain ⟨t, ht, ht', band⟩ := phases a ha (n+1)
  obtain ⟨m, _, px⟩ := band n (by omega)
  obtain ⟨l, _, py⟩ := band (n+1) le_rfl
  have lt : a n < a (n+1) := inc (Nat.lt_succ_self n)
  have hole := obstruct (z:=l-m) hg (px (by omega)) (py ((show 16384 ≤ a n by omega).trans lt.le)) ht ht' (by
    rw [Nat.cast_sub lt.le, Int.cast_sub]
    ring)
  have one : representations a (n+1) (a n+2) = 1 := by
    apply rep_one (i:=1) (j:=n) hn1 (by omega) (by rw [ha.2.1,add_comm])
    intro u v uv vn eq
    have huv := inc uv
    have lv : 16384 ≤ a v := by omega
    have hu : a u = 2 := by
      by_contra ne
      obtain ⟨mu,pu,_⟩ := band u (by omega)
      obtain ⟨mv,_,pv⟩ := band v (by omega)
      have er : (a u : ℝ) + a v = (a n : ℝ) + 2 := by exact_mod_cast eq
      exact sumHole (z:=mu+mv-m) (pu ne) (pv lv) hole (by
        push_cast
        linear_combination -t * er)
    exact ⟨inc.injective (hu.trans ha.2.1.symm), inc.injective (by omega)⟩
  have hsmall : a (n+1) ≤ a n + 2 := (ha.2.2 (n+1) (by omega)).2
    (show a n < a n + 2 ∧ representations a (n+1) (a n+2) = 1 from ⟨by omega,one⟩)
  simp [conjecturedGaps] at hg
  omega


end OMA.R_oeis_a072540_c2_R1
