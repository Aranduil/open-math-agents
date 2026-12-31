import OMAStatements.S_mo_487238_c2

namespace OMA
open OMA.S_mo_487238_c2

section
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : CominusculeMaxParabolic n V)

lemma cinj (c d : Fin n → ℝ) (h : ∑ i, c i • R.α i = ∑ i, d i • R.α i) (i : Fin n) :
    c i = d i := by
  have h0 : ∑ i, (c i - d i) • R.α i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have := Fintype.linearIndependent_iff.1 R.α_linIndep _ h0 i
  linarith

lemma single_sum (i : Fin n) : ∑ j, (if j = i then (1 : ℝ) else 0) • R.α j = R.α i := by
  simp

lemma coeff_alpha (i j : Fin n) : (R.coeff (R.α i) j : ℝ) = if j = i then 1 else 0 :=
  cinj R (fun j => (R.coeff (R.α i) j : ℝ)) (fun j => if j = i then 1 else 0)
    (by rw [← R.pos_decomp _ (R.α_mem_pos i), single_sum]) j

lemma mem_cot (μ : V) :
    μ ∈ cotangentWeights R ↔ ∃ γ ∈ R.posRoots, 0 < R.coeff γ R.k ∧ -γ = μ := by
  simp [cotangentWeights, and_assoc]

lemma low_mem : -R.α R.k ∈ cotangentWeights R := by
  rw [mem_cot]
  refine ⟨_, R.α_mem_pos _, ?_, rfl⟩
  have := coeff_alpha R R.k R.k
  rw [if_pos rfl] at this
  have h : R.coeff (R.α R.k) R.k = 1 := by exact_mod_cast this
  omega

lemma low_dom : IsLeviDominant R (-R.α R.k) := by
  intro j hj
  unfold corootPair
  refine div_nonneg ?_ real_inner_self_nonneg
  have := R.α_obtuse R.k j hj.symm
  rw [inner_neg_left]
  linarith

lemma low_high : IsLeviHighest R (-R.α R.k) := by
  refine ⟨low_mem R, fun ν hν => ?_⟩
  obtain ⟨γ, hγ, hk, rfl⟩ := (mem_cot R _).1 hν
  have h1 : R.coeff γ R.k = 1 := le_antisymm (R.cominuscule γ hγ) hk
  refine ⟨fun j => if j = R.k then 0 else R.coeff γ j, by simp, ?_⟩
  have h2 : ∑ j, (((if j = R.k then 0 else R.coeff γ j : ℕ) : ℝ)) • R.α j
      = ∑ j, (R.coeff γ j : ℝ) • R.α j - ∑ j, (if j = R.k then (1 : ℝ) else 0) • R.α j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = R.k
    · simp [h, h1]
    · simp [h]
  rw [h2, ← R.pos_decomp γ hγ, single_sum]
  abel

lemma high_unique (μ : V) (h : IsLeviHighest R μ) : μ = -R.α R.k := by
  obtain ⟨m, -, hm⟩ := h.2 _ (low_mem R)
  obtain ⟨m', -, hm'⟩ := (low_high R).2 _ h.1
  have h0 : ∑ j, ((m j : ℝ) + m' j) • R.α j = ∑ j, (0 : ℝ) • R.α j := by
    simp only [add_smul, Finset.sum_add_distrib, ← hm, ← hm']
    simp only [zero_smul, Finset.sum_const_zero]
    abel
  have h1 : ∀ j, (m j : ℝ) = 0 := fun j => by
    have := cinj R _ _ h0 j
    have h2 : (0 : ℝ) ≤ m j := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ m' j := Nat.cast_nonneg _
    linarith
  simp only [h1, zero_smul, Finset.sum_const_zero] at hm
  exact sub_eq_zero.1 hm

lemma raise_not_mem (j : Fin n) (hj : j ≠ R.k) : -R.α R.k + R.α j ∉ cotangentWeights R := by
  intro h
  obtain ⟨γ, hγ, -, he⟩ := (mem_cot R _).1 h
  have h1 : ∑ i, (R.coeff γ i : ℝ) • R.α i
      = ∑ i, ((if i = R.k then (1 : ℝ) else 0) - (if i = j then 1 else 0)) • R.α i := by
    simp only [sub_smul, Finset.sum_sub_distrib, single_sum]
    rw [← R.pos_decomp γ hγ, ← neg_neg γ, he]
    abel
  have := cinj R _ _ h1 j
  have h2 : (0 : ℝ) ≤ R.coeff γ j := Nat.cast_nonneg _
  simp only [if_neg hj, if_true] at this
  linarith
end
noncomputable def al : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, -1], !₂[0, 2]]

lemma ext2 {x y : EuclideanSpace ℝ (Fin 2)} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 :=
  ⟨fun h => by simp [h], fun h => by ext i; fin_cases i; exacts [h.1, h.2]⟩

lemma al00 : al 0 0 = 1 := by simp [al]
lemma al01 : al 0 1 = -1 := by simp [al]
lemma al10 : al 1 0 = 0 := by simp [al]
lemma al11 : al 1 1 = 2 := by simp [al]

noncomputable def cf (v : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℕ :=
  ![⌊v 0⌋₊, ⌊(v 0 + v 1) / 2⌋₊]

open Classical in
noncomputable def pr : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {al 0, al 1, al 0 + al 1, (2 : ℝ) • al 0 + al 1}

lemma mem_pr (γ : EuclideanSpace ℝ (Fin 2)) :
    γ ∈ pr ↔ γ = al 0 ∨ γ = al 1 ∨ γ = al 0 + al 1 ∨ γ = (2 : ℝ) • al 0 + al 1 := by
  simp [pr]

lemma cf1 : cf (al 0) 0 = 1 ∧ cf (al 0) 1 = 0 := by
  constructor <;> norm_num [cf, al00, al01]
lemma cf2 : cf (al 1) 0 = 0 ∧ cf (al 1) 1 = 1 := by
  constructor <;> norm_num [cf, al10, al11]
lemma cf3 : cf (al 0 + al 1) 0 = 1 ∧ cf (al 0 + al 1) 1 = 1 := by
  constructor <;> norm_num [cf, al00, al01, al10, al11]
lemma cf4 : cf ((2 : ℝ) • al 0 + al 1) 0 = 2 ∧ cf ((2 : ℝ) • al 0 + al 1) 1 = 1 := by
  constructor <;> norm_num [cf, al00, al01, al10, al11]

lemma inn (x y : EuclideanSpace ℝ (Fin 2)) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

noncomputable def RR : CominusculeMaxParabolic 2 (EuclideanSpace ℝ (Fin 2)) where
  α := al
  α_linIndep := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two, ext2] at hg
    simp [al00, al01, al10, al11] at hg
    obtain ⟨h0, h1⟩ := hg
    intro i
    fin_cases i
    · exact h0
    · simpa [h0] using h1
  α_obtuse := by
    intro i j hij
    rw [inn]
    fin_cases i <;> fin_cases j <;> simp [al00, al01, al10, al11] at hij ⊢
  posRoots := pr
  α_mem_pos := by
    intro i
    rw [mem_pr]
    fin_cases i <;> simp
  coeff := cf
  pos_decomp := by
    intro γ h
    rw [mem_pr] at h
    rw [Fin.sum_univ_two]
    rcases h with rfl | rfl | rfl | rfl
    · simp [cf1.1, cf1.2]
    · simp [cf2.1, cf2.2]
    · simp [cf3.1, cf3.2]
    · simp [cf4.1, cf4.2]
  k := 1
  cominuscule := by
    intro γ h
    rw [mem_pr] at h
    rcases h with rfl | rfl | rfl | rfl
    · simp [cf1.2]
    · simp [cf2.2]
    · simp [cf3.2]
    · simp [cf4.2]

lemma cp (μ : EuclideanSpace ℝ (Fin 2)) :
    corootPair RR μ 0 = μ 0 - μ 1 ∧ corootPair RR μ 1 = μ 1 := by
  have h0 : RR.α = al := rfl
  constructor <;> simp only [corootPair, inn, h0, al00, al01, al10, al11] <;> ring

lemma cotR (μ : EuclideanSpace ℝ (Fin 2)) : μ ∈ cotangentWeights RR ↔
    μ = -al 1 ∨ μ = -(al 0 + al 1) ∨ μ = -((2 : ℝ) • al 0 + al 1) := by
  rw [mem_cot]
  change (∃ γ ∈ pr, 0 < cf γ 1 ∧ -γ = μ) ↔ _
  constructor
  · rintro ⟨γ, h, hc, rfl⟩
    rw [mem_pr] at h
    rcases h with rfl | rfl | rfl | rfl
    · simp [cf1.2] at hc
    · simp
    · simp
    · simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, (mem_pr _).2 (by simp), by simp [cf2.2], rfl⟩
    · exact ⟨_, (mem_pr _).2 (by simp), by simp [cf3.2], rfl⟩
    · exact ⟨_, (mem_pr _).2 (by simp), by simp [cf4.2], rfl⟩

lemma domR (μ : EuclideanSpace ℝ (Fin 2)) : IsLeviDominant RR μ ↔ 0 ≤ μ 0 - μ 1 := by
  rw [← (cp μ).1]
  constructor
  · intro h
    exact h 0 (by change (0 : Fin 2) ≠ 1; decide)
  · intro h j hj
    fin_cases j
    · exact h
    · exact absurd rfl hj

lemma part2 : ∃ (R : CominusculeMaxParabolic 2 (EuclideanSpace ℝ (Fin 2)))
       (lam : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      R.k = 1 ∧
      (∀ i j : Fin 2, corootPair R (lam i) j = if i = j then 1 else 0) ∧
      let a1 := R.α 0
      let a2 := R.α 1
      let w0 := -a2
      let w1 := -(a1 + a2)
      let w2 := -((2 : ℝ) • a1 + a2)
      corootPair R a1 1 = -1 ∧
      corootPair R a2 0 = -2 ∧
      (∀ γ : EuclideanSpace ℝ (Fin 2),
        γ ∈ R.posRoots ↔ γ = a1 ∨ γ = a2 ∨ γ = a1 + a2 ∨ γ = (2 : ℝ) • a1 + a2) ∧
      (∀ μ : EuclideanSpace ℝ (Fin 2),
        μ ∈ cotangentWeights R ↔ μ = w0 ∨ μ = w1 ∨ μ = w2) ∧
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w1 ≠ w2 ∧
      w0 = (2 : ℝ) • lam 0 - (2 : ℝ) • lam 1 ∧
      w1 = -lam 1 ∧
      w2 = -((2 : ℝ) • lam 0) ∧
      corootPair R w0 0 = 2 ∧
      corootPair R w1 0 = 0 ∧
      corootPair R w2 0 = -2 ∧
      IsLeviDominant R w0 ∧
      IsLeviDominant R w1 ∧
      ¬ IsLeviDominant R w2 ∧
      IsLeviHighest R w0 ∧
      ¬ IsLeviHighest R w1 ∧
      w1 + a1 = w0 := by
  refine ⟨RR, ![!₂[1, 0], !₂[1, 1]], rfl, ?_, ?_⟩
  · intro i j
    fin_cases j
    · refine (cp _).1.trans ?_
      fin_cases i <;> simp
    · refine (cp _).2.trans ?_
      fin_cases i <;> simp
  have hne : -al 1 ≠ -(al 0 + al 1) := by
    rw [Ne, ext2]; simp [al00, al01, al10, al11]
  change corootPair RR (al 0) 1 = -1 ∧ corootPair RR (al 1) 0 = -2 ∧ _
  refine ⟨?_, ?_, mem_pr, cotR, hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, low_dom RR, ?_, ?_,
    low_high RR, fun h => hne (high_unique RR _ h).symm, ?_⟩
  · rw [(cp _).2, al01]
  · rw [(cp _).1, al10, al11]; norm_num
  · change -al 1 ≠ -((2 : ℝ) • al 0 + al 1)
    rw [Ne, ext2]; simp [al00, al01, al10, al11]
  · change -(al 0 + al 1) ≠ -((2 : ℝ) • al 0 + al 1)
    rw [Ne, ext2]; simp [al00, al01, al10, al11]
  · change -al 1 = _
    rw [ext2]; simp [al10, al11]
  · change -(al 0 + al 1) = _
    rw [ext2]; norm_num [al00, al01, al10, al11]
  · change -((2 : ℝ) • al 0 + al 1) = _
    rw [ext2]; simp [al00, al01, al10, al11]
  · refine (cp (-al 1)).1.trans ?_
    simp [al10, al11]
  · refine (cp (-(al 0 + al 1))).1.trans ?_
    norm_num [al00, al01, al10, al11]
  · refine (cp (-((2 : ℝ) • al 0 + al 1))).1.trans ?_
    norm_num [al00, al01, al10, al11]
  · refine (domR (-(al 0 + al 1))).2 ?_
    norm_num [al00, al01, al10, al11]
  · refine fun h => absurd ((domR (-((2 : ℝ) • al 0 + al 1))).1 h) ?_
    norm_num [al00, al01, al10, al11]
  · change -(al 0 + al 1) + al 0 = -al 1
    abel
def U0 : Matrix (Fin 4) (Fin 4) ℂ := !![0,0,0,0; 0,0,0,0; 0,0,0,0; 0,1,0,0]
def U1 : Matrix (Fin 4) (Fin 4) ℂ := !![0,0,0,0; 0,0,0,0; 0,1,0,0; 1,0,0,0]
def U2 : Matrix (Fin 4) (Fin 4) ℂ := !![0,0,0,0; 0,0,0,0; 1,0,0,0; 0,0,0,0]
def u3 : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![U0, U1, U2]
def h3 : Matrix (Fin 4) (Fin 4) ℂ := !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
def e3 : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,0,0; 0,0,0,0; 0,0,0,0; 0,0,-1,0]
def f3 : Matrix (Fin 4) (Fin 4) ℂ := !![0,0,0,0; 1,0,0,0; 0,0,0,-1; 0,0,0,0]
def H3 : Matrix (Fin 3) (Fin 3) ℂ := !![2,0,0; 0,0,0; 0,0,-2]
def E3 : Matrix (Fin 3) (Fin 3) ℂ := !![0,-2,0; 0,0,-1; 0,0,0]
def F3 : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,0; -1,0,0; 0,-2,0]

lemma Emul (v : Fin 3 → ℂ) : E3.mulVec v = ![-2 * v 1, -v 2, 0] := by
  ext i; fin_cases i <;> simp [E3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
lemma Fmul (v : Fin 3 → ℂ) : F3.mulVec v = ![0, -v 0, -2 * v 1] := by
  ext i; fin_cases i <;> simp [F3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
lemma Hmul (v : Fin 3 → ℂ) : H3.mulVec v = ![2 * v 0, 0, -2 * v 2] := by
  ext i; fin_cases i <;> simp [H3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma irr3 (W : Submodule ℂ (Fin 3 → ℂ))
    (h : ∀ v ∈ W, H3.mulVec v ∈ W ∧ E3.mulVec v ∈ W ∧ F3.mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hb
  have key : ∀ c : ℂ, c ≠ 0 → (![c, 0, 0] : Fin 3 → ℂ) ∈ W → (![1, 0, 0] : Fin 3 → ℂ) ∈ W := by
    intro c hc hm
    have := W.smul_mem c⁻¹ hm
    convert this using 1
    ext i; fin_cases i <;> simp [hc]
  have h0 : (![1, 0, 0] : Fin 3 → ℂ) ∈ W := by
    have h1 := (h v hv).2.1
    have h2 := (h _ h1).2.1
    rw [Emul, Emul] at h2
    rw [Emul] at h1
    by_cases c2 : v 2 = 0
    · by_cases c1 : v 1 = 0
      · refine key (v 0) (fun c0 => hv0 ?_) ?_
        · ext i; fin_cases i <;> simp [c0, c1, c2]
        · convert hv using 1
          ext i; fin_cases i <;> simp [c1, c2]
      · refine key (-2 * v 1) (by simp [c1]) ?_
        simpa [c2] using h1
    · refine key (2 * v 2) (by simp [c2]) ?_
      simpa using h2
  have h1 := (h _ h0).2.2
  have h2 := (h _ h1).2.2
  rw [Fmul, Fmul] at h2
  rw [Fmul] at h1
  rw [Submodule.eq_top_iff']
  intro x
  have := W.add_mem (W.add_mem (W.smul_mem (x 0) h0) (W.smul_mem (-x 1) h1))
    (W.smul_mem (x 2 / 2) h2)
  convert this using 1
  ext i; fin_cases i <;> simp

lemma uu3 (a b : Fin 3) : u3 a * u3 b = 0 := by
  fin_cases a <;> fin_cases b <;>
    (simp [u3, U0, U1, U2]; ext i j; fin_cases i <;> fin_cases j <;> rfl)

lemma ab3 : ∀ i j : Fin 3, u3 i * u3 j - u3 j * u3 i = 0 := by
  intro a b
  rw [uu3, uu3, sub_zero]

lemma us3 : ∀ i : Fin 3, InSp4 (u3 i) := by
  intro k; unfold InSp4; ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [u3, U0, U1, U2, sympJ, Matrix.mul_apply, Fin.sum_univ_four]


lemma acth : ∀ j : Fin 3, h3 * u3 j - u3 j * h3 = ∑ i : Fin 3, H3 i j • u3 i := by
  intro k; rw [Fin.sum_univ_three]; fin_cases k
  · change h3 * U0 - U0 * h3 = (2 : ℂ) • U0 + (0 : ℂ) • U1 + (0 : ℂ) • U2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [h3, U0, U1, U2, Matrix.mul_apply, Fin.sum_univ_four]
  · change h3 * U1 - U1 * h3 = (0 : ℂ) • U0 + (0 : ℂ) • U1 + (0 : ℂ) • U2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [h3, U0, U1, U2, Matrix.mul_apply, Fin.sum_univ_four]
  · change h3 * U2 - U2 * h3 = (0 : ℂ) • U0 + (0 : ℂ) • U1 + (-2 : ℂ) • U2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [h3, U0, U1, U2, Matrix.mul_apply, Fin.sum_univ_four]


lemma acte : ∀ j : Fin 3, e3 * u3 j - u3 j * e3 = ∑ i : Fin 3, E3 i j • u3 i := by
  intro k; rw [Fin.sum_univ_three]; fin_cases k
  · change e3 * U0 - U0 * e3 = (0 : ℂ) • U0 + (0 : ℂ) • U1 + (0 : ℂ) • U2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [e3, U0, U1, U2, Matrix.mul_apply, Fin.sum_univ_four]
  · change e3 * U1 - U1 * e3 = (-2 : ℂ) • U0 + (0 : ℂ) • U1 + (0 : ℂ) • U2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [e3, U0, U1, U2, Matrix.mul_apply, Fin.sum_univ_four]
  · change e3 * U2 - U2 * e3 = (0 : ℂ) • U0 + (-1 : ℂ) • U1 + (0 : ℂ) • U2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [e3, U0, U1, U2, Matrix.mul_apply, Fin.sum_univ_four]


lemma actf : ∀ j : Fin 3, f3 * u3 j - u3 j * f3 = ∑ i : Fin 3, F3 i j • u3 i := by
  intro k; rw [Fin.sum_univ_three]; fin_cases k
  · change f3 * U0 - U0 * f3 = (0 : ℂ) • U0 + (-1 : ℂ) • U1 + (0 : ℂ) • U2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [f3, U0, U1, U2, Matrix.mul_apply, Fin.sum_univ_four]
  · change f3 * U1 - U1 * f3 = (0 : ℂ) • U0 + (0 : ℂ) • U1 + (-2 : ℂ) • U2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [f3, U0, U1, U2, Matrix.mul_apply, Fin.sum_univ_four]
  · change f3 * U2 - U2 * f3 = (0 : ℂ) • U0 + (0 : ℂ) • U1 + (0 : ℂ) • U2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [f3, U0, U1, U2, Matrix.mul_apply, Fin.sum_univ_four]


lemma part3 : ∃ (h1 e1 f1 : Matrix (Fin 4) (Fin 4) ℂ)
       (u : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
       (H E F : Matrix (Fin 3) (Fin 3) ℂ),
      InSp4 h1 ∧ InSp4 e1 ∧ InSp4 f1 ∧
      (∀ i : Fin 3, InSp4 (u i)) ∧
      LinearIndependent ℂ u ∧
      (∀ i j : Fin 3, u i * u j - u j * u i = 0) ∧
      h1 * e1 - e1 * h1 = (2 : ℂ) • e1 ∧
      h1 * f1 - f1 * h1 = -(2 : ℂ) • f1 ∧
      e1 * f1 - f1 * e1 = h1 ∧
      (∀ j : Fin 3, h1 * u j - u j * h1 = ∑ i : Fin 3, H i j • u i) ∧
      (∀ j : Fin 3, e1 * u j - u j * e1 = ∑ i : Fin 3, E i j • u i) ∧
      (∀ j : Fin 3, f1 * u j - u j * f1 = ∑ i : Fin 3, F i j • u i) ∧
      H * E - E * H = (2 : ℂ) • E ∧
      H * F - F * H = -(2 : ℂ) • F ∧
      E * F - F * E = H ∧
      H.mulVec (Pi.single 0 1) = (2 : ℂ) • Pi.single 0 1 ∧
      H.mulVec (Pi.single 1 1) = (0 : ℂ) • Pi.single 1 1 ∧
      H.mulVec (Pi.single 2 1) = -(2 : ℂ) • Pi.single 2 1 ∧
      E.mulVec (Pi.single 0 1) = 0 ∧
      E.mulVec (Pi.single 1 1) ≠ 0 ∧
      (∀ v : Fin 3 → ℂ, E.mulVec v = 0 ↔ ∃ c : ℂ, v = c • Pi.single 0 1) ∧
      (∀ W : Submodule ℂ (Fin 3 → ℂ),
        (∀ v ∈ W, H.mulVec v ∈ W ∧ E.mulVec v ∈ W ∧ F.mulVec v ∈ W) →
        W = ⊥ ∨ W = ⊤) := by
  refine ⟨h3, e3, f3, u3, H3, E3, F3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, irr3⟩
  · unfold InSp4; ext i j
    fin_cases i <;> fin_cases j <;> simp [h3, sympJ, Matrix.mul_apply, Fin.sum_univ_four]
  · unfold InSp4; ext i j
    fin_cases i <;> fin_cases j <;> simp [e3, sympJ, Matrix.mul_apply, Fin.sum_univ_four]
  · unfold InSp4; ext i j
    fin_cases i <;> fin_cases j <;> simp [f3, sympJ, Matrix.mul_apply, Fin.sum_univ_four]
  · exact us3
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have h0 := congrFun (congrFun hg 3) 1
    have h1 := congrFun (congrFun hg 3) 0
    have h2 := congrFun (congrFun hg 2) 0
    simp [u3, U0, U1, U2] at h0 h1 h2
    intro i
    fin_cases i
    exacts [h0, h1, h2]
  · exact ab3
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [h3, e3, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [h3, f3, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h3, e3, f3, Matrix.mul_apply, Fin.sum_univ_four]
  · exact acth
  · exact acte
  · exact actf
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H3, E3, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H3, F3, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H3, E3, F3, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Hmul]; ext i; fin_cases i <;> simp
  · rw [Hmul]; ext i; fin_cases i <;> simp
  · rw [Hmul]; ext i; fin_cases i <;> simp
  · rw [Emul]; ext i; fin_cases i <;> simp
  · rw [Emul]; intro h; simpa using congrFun h 0
  · intro v
    rw [Emul]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [h0, h1]
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_487238_c2.main := by
  refine ⟨fun n V _ _ R => ⟨OMA.low_mem R, OMA.low_dom R, OMA.low_high R, OMA.high_unique R,
    OMA.raise_not_mem R⟩, OMA.part2, OMA.part3⟩
