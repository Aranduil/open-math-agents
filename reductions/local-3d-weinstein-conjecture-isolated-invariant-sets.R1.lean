import OMAStatements.S_local_3d_weinstein_conjecture_isolated_invariant_sets

/-!
# A finite sampling criterion for the local 3D Weinstein conjecture

Source: https://arxiv.org/abs/2611.39584, Conjecture 1.1
Credit: @winsid96

Use the paper's version as in the parent statement. Only K needs to be
compact. The closed embedded M can be noncompact.

At mesh h = 1/n consider nonempty finite subsets of M within distance h
of K. Require each time-h image to lie within h² of the sample set. The
remaining geometric problem H2 asks for such samples of size at most a n
for a fixed a along an unbounded sequence of n.

Lean proves that a choice of successors gives a return with elapsed time
between 1 and 1+a and error at most ((a+2)L+1)/n at a point of K. The
period can be that of a repeated cycle. Transporting each defect by the
remaining flow uses its Lipschitz constant only once per defect. Compactness
now gives a periodic orbit. Neither invariance nor isolation is needed
for this implication. They are available to prove H2.

H1 is a regularity step. On paper the smooth contact and normalization
conditions give the smooth Reeb vector field in slice charts by solving
a nonsingular linear system. Uniqueness identifies the given trajectories
with the smooth flow. For the uniform estimate use compactness of the
closed two-neighborhood of K intersected with M, and bounded times.
Local Lipschitz estimates in smooth slice charts handle nearby pairs,
and boundedness of the image handles separated pairs.
-/

namespace OMA.R_local_3d_weinstein_conjecture_isolated_invariant_sets_R1

open Function Set

section

/-- Repeat a cycle of a finite map just enough to reach the prescribed number
of steps. This prevents a sequence of physical periods from collapsing to zero. -/
lemma repeatCycle {X : Type} [Fintype X] (f : X → X) (x : X) (n : ℕ) :
    ∃ y : X, ∃ k : ℕ, n ≤ k ∧ k ≤ n + Fintype.card X ∧ f^[k] y = y := by
  have hab : ∃ i j : ℕ, i < j ∧ f^[i] x = f^[j] x := by
    obtain ⟨i, j, eq, ne⟩ : ∃ i j : ℕ, f^[i] x = f^[j] x ∧ i ≠ j := by
      simpa [Injective] using not_injective_infinite_finite (f^[·] x)
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i, j, h, eq⟩
    · exact ⟨j, i, h, eq.symm⟩
  obtain ⟨i, j, hij, eq⟩ := hab
  let y := f^[i] x
  have hper : IsPeriodicPt f (j-i) y := by
    change f^[j-i] (f^[i] x) = f^[i] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, eq]
  let m := minimalPeriod f y
  have hm : 0 < m := hper.minimalPeriod_pos (by omega)
  refine ⟨y, (n / m + 1) * m, ?_, ?_, (isPeriodicPt_minimalPeriod f y).const_mul _⟩
  · rw [Nat.add_one_mul]
    have := Nat.mod_lt n hm
    have he := Nat.mod_add_div n m
    rw [Nat.mul_comm m] at he
    omega
  · rw [Nat.add_one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) minimalPeriod_le_card

end

section

variable {E X : Type} [MetricSpace E]

/-- Transport each error for the remaining time. The same Lipschitz constant
applies to every term, so the error bound grows linearly in the number of steps. -/
lemma transportErrors (f : X → X) (u : X → E) (φ : ℝ → E → E)
    {h B c : ℝ} (hh : 0 ≤ h)
    (step : ∀ x : X, ∀ t : ℝ, 0 ≤ t → t + h ≤ B →
       dist (φ (t+h) (u x)) (φ t (u (f x))) ≤ c)
    (k : ℕ) (x : X) (hk : k * h ≤ B) :
    dist (φ (k * h) (u x)) (φ 0 (u (f^[k] x))) ≤ k * c := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hk
    rw [Nat.cast_succ, add_mul, one_mul, iterate_succ_apply, add_mul, one_mul, add_comm _ c]
    exact (dist_triangle _ _ _).trans (add_le_add
      (step x (k * h) (by positivity) hk) (ih (f x) (by linarith)))

/-- Finite approximate invariance produces an approximate return at a time
in a fixed compact interval, even for samples off the invariant set. -/
lemma sampleReturn [Fintype X] (f : X → X) (u : X → E) (φ : ℝ → E → E)
    (K : Set E) (x : X) (n : ℕ) {h B c d : ℝ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hn : (n : ℝ) * h = 1)
    (hb : ((n : ℝ) + Fintype.card X) * h ≤ B)
    (step : ∀ x : X, ∀ t : ℝ, 0 ≤ t → t + h ≤ B →
       dist (φ (t+h) (u x)) (φ t (u (f x))) ≤ c)
    (near : ∀ y : X, ∃ z ∈ K, ∀ t ∈ Icc 1 B,
      dist (φ t z) (φ t (u y)) + dist (φ 0 (u y)) z ≤ d) :
    ∃ t ∈ Icc 1 B, ∃ z ∈ K,
      dist (φ t z) z ≤ d + ((n : ℝ) + Fintype.card X) * c := by
  obtain ⟨y,k,hk,hk',eq⟩ := repeatCycle f x n
  have ku : (k : ℝ) ≤ (n : ℝ) + Fintype.card X := by exact_mod_cast hk'
  have ht : (k : ℝ) * h ∈ Icc 1 B :=
    ⟨hn.ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh),
      (mul_le_mul_of_nonneg_right ku hh).trans hb⟩
  obtain ⟨z,hz,hnear⟩ := near y
  refine ⟨_,ht,z,hz,?_⟩
  have he := transportErrors f u φ hh step k y ht.2
  rw [eq] at he
  have hend := hnear _ ht
  have hd := dist_triangle (φ (k*h) z) (φ (k*h) (u y)) (φ 0 (u y))
  linarith [dist_triangle (φ (k*h) z) (φ 0 (u y)) z,
    mul_le_mul_of_nonneg_right ku hc]

end

section

variable {E : Type} [MetricSpace E]

lemma returnFromCompactness {K : Set E} (hk : IsCompact K) (hne : K.Nonempty)
    (φ : ℝ → E → E) {B : ℝ} (hb : 1 ≤ B)
    (cont : ContinuousOn (fun q : ℝ × E => φ q.1 q.2) (Icc 1 B ×ˢ K))
    (returns : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Icc 1 B, ∃ z ∈ K, dist (φ t z) z < ε) :
    ∃ z ∈ K, ∃ t : ℝ, 0 < t ∧ φ t z = z := by
  have hc : IsCompact (Icc 1 B ×ˢ K) := isCompact_Icc.prod hk
  have hn : (Icc 1 B ×ˢ K).Nonempty := (nonempty_Icc.mpr hb).prod hne
  obtain ⟨⟨t,z⟩,⟨ht,hz⟩,hmin⟩ := hc.exists_isMinOn hn
    (continuous_dist.comp_continuousOn (cont.prodMk continuousOn_snd))
  refine ⟨z,hz,t,lt_of_lt_of_le zero_lt_one ht.1, dist_eq_zero.mp ?_⟩
  by_contra h
  obtain ⟨s,hs,y,hy,he⟩ := returns _ (lt_of_le_of_ne dist_nonneg (Ne.symm h))
  exact he.not_ge (hmin (show (s,y) ∈ Icc 1 B ×ˢ K from ⟨hs,hy⟩))

/-- Explicit constant in the error bound at mesh size 1/n. -/
lemma costBound {n m a : ℕ} {L ε : ℝ} (hn : 0 < n) (hm : m ≤ a*n)
    (hl : 0 ≤ L) (hε : ((a : ℝ) + 2) * L + 1 < ε * n) :
    (L * (1 / n) + 1 / n) + ((n : ℝ) + m) * (L * (1 / n)^2) < ε := by
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  have mm : (m : ℝ) ≤ (a : ℝ) * n := by exact_mod_cast hm
  calc
    _ ≤ (L * (1 / n) + 1 / n) + ((n : ℝ) + a*n) * (L * (1 / n)^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl mm) (by positivity))
    _ = (((a : ℝ) + 2) * L + 1) / n := by field_simp; ring
    _ < ε := (div_lt_iff₀ nn).2 hε

end

open OMA.S_local_3d_weinstein_conjecture_isolated_invariant_sets

/-- Regularity on bounded time intervals. The spatial estimate only concerns
the compact part of M within distance two of K. -/
def H1 : Prop :=
  ∀ (M : Set E7) (A R : E7 → E7) (φ : ℝ → E7 → E7) (K : Set E7),
      IsSmooth3Submanifold M →
      IsContactForm M A →
      IsReebVectorField M A R →
      IsReebFlow M R φ →
      IsIsolatedInvariantSet M φ K →
      ∀ B : ℝ, 1 ≤ B →
      ContinuousOn (fun q : ℝ × E7 => φ q.1 q.2) (Icc 1 B ×ˢ K) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 B,
        ∀ x ∈ M, (∃ z ∈ K, dist x z ≤ 2) →
        ∀ y ∈ M, (∃ z ∈ K, dist y z ≤ 2) →
          dist (φ t x) (φ t y) ≤ L * dist x y

/-- The geometric question. At arbitrarily fine meshes find a linearly
bounded number of samples near K, each with an approximate successor.
No choice of a start, period, or ordering of the samples is required. -/
def H2 : Prop :=
  ∀ (M : Set E7) (A R : E7 → E7) (φ : ℝ → E7 → E7) (K : Set E7),
      IsSmooth3Submanifold M →
      IsContactForm M A →
      IsReebVectorField M A R →
      IsReebFlow M R φ →
      IsIsolatedInvariantSet M φ K →
      ∃ a : ℕ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ S : Finset E7,
        S.Nonempty ∧ S.card ≤ a * n ∧
        ∀ x ∈ S, x ∈ M ∧ (∃ z ∈ K, dist x z ≤ 1 / (n : ℝ)) ∧
          ∃ y ∈ S, dist (φ (1 / (n : ℝ)) x) y ≤ (1 / (n : ℝ)) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_local_3d_weinstein_conjecture_isolated_invariant_sets.main := by
  intro regular sample M A R φ K smooth contact reeb flow iso
  obtain ⟨a, data⟩ := sample M A R φ K smooth contact reeb flow iso
  let B := 1 + (a : ℝ)
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  obtain ⟨cont,L,hL,lip⟩ := regular M A R φ K smooth contact reeb flow iso B hb
  obtain ⟨sub,hk,hne,_⟩ := iso
  obtain ⟨start,maps,comp,_⟩ := flow
  refine returnFromCompactness hk hne φ hb cont ?_
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt ((((a : ℝ) + 2) * L + 1) / ε)
  obtain ⟨n,hn,S,ne,card,good⟩ := data N
  have np : 0 < n := by omega
  have nn : (0 : ℝ) < n := by exact_mod_cast np
  let h : ℝ := 1 / n
  have hh : 0 ≤ h := by unfold h; positivity
  have hu : h ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast np) nn.le
  have hnh : (n : ℝ) * h = 1 := mul_div_cancel₀ _ nn.ne'
  have hsize : Fintype.card S ≤ a * n := by simpa using card
  have htime : ((n : ℝ) + Fintype.card S) * h ≤ B := by
    have hs : (Fintype.card S : ℝ) ≤ (a : ℝ) * n := by exact_mod_cast hsize
    calc
      _ ≤ ((n : ℝ) + a * n) * h := mul_le_mul_of_nonneg_right (add_le_add le_rfl hs) hh
      _ = B := by rw [add_mul, mul_assoc, hnh, mul_one]
  have next : ∀ x : S, ∃ y : S, dist (φ h x.val) y.val ≤ h^2 := by
    intro x
    obtain ⟨y,hy,close⟩ := (good _ x.property).2.2
    exact ⟨⟨y,hy⟩,close⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice next
  have step : ∀ x : S, ∀ t : ℝ, 0 ≤ t → t + h ≤ B →
      dist (φ (t+h) x.val) (φ t (f x).val) ≤ L * h^2 := by
    intro x t ht ht'
    obtain ⟨hx,_⟩ := good _ x.property
    obtain ⟨hy,⟨z,hz,hzy⟩,_⟩ := good _ (f x).property
    rw [← comp t h _ hx]
    have hz' : dist (φ h x.val) z ≤ 2 := by
      refine (dist_triangle _ (f x).val _).trans ?_
      change dist (f x).val z ≤ h at hzy
      nlinarith [hf x]
    refine (lip t ⟨ht,by linarith⟩ _ (maps h _ hx) ⟨z,hz,hz'⟩ _ hy ⟨z,hz,?_⟩).trans
      (mul_le_mul_of_nonneg_left (hf x) hL)
    exact hzy.trans (hu.trans (by norm_num))
  have near : ∀ y : S, ∃ z ∈ K, ∀ t ∈ Icc 1 B,
      dist (φ t z) (φ t y.val) + dist (φ 0 y.val) z ≤ L * h + h := by
    intro y
    obtain ⟨hy,⟨z,hz,hzy⟩,_⟩ := good _ y.property
    refine ⟨z,hz,fun t ht => ?_⟩
    rw [start _ hy]
    refine add_le_add ?_ hzy
    refine (lip t ⟨zero_le_one.trans ht.1,ht.2⟩ _ (sub hz)
      ⟨z,hz,by simp⟩ _ hy ⟨z,hz,hzy.trans (hu.trans (by norm_num))⟩).trans ?_
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_left hzy hL
  obtain ⟨x,hx⟩ := ne
  obtain ⟨t,ht,z,hz,hd⟩ := sampleReturn f Subtype.val φ K ⟨x,hx⟩ n
    hh (by positivity) hnh htime step near
  refine ⟨t,ht,z,hz,hd.trans_lt (costBound np hsize hL ?_)⟩
  rw [mul_comm ε]
  exact (div_lt_iff₀ he).mp (hN.trans (by exact_mod_cast hn))

end OMA.R_local_3d_weinstein_conjecture_isolated_invariant_sets_R1
