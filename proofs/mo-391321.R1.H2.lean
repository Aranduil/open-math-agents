import OMAReductions.R_mo_391321_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_391321_R1_H2
open Topology Matrix


lemma uniq {Q B X : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group B]
    [TopologicalSpace X] (π : Q →* B) (hD : DiscreteTopology π.ker) {A : Set X}
    (hA : IsPreconnected A) {f g : X → Q}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A) (h : ∀ a ∈ A, π (f a) = π (g a)) {a0 : X}
    (h0 : a0 ∈ A) (e : f a0 = g a0) : ∀ a ∈ A, f a = g a := by
  let F : A → π.ker := fun a => ⟨f a * (g a)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h a a.2, mul_inv_cancel]⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    exact (hf.comp_continuous continuous_subtype_val (fun a => a.2)).mul
      (hg.comp_continuous continuous_subtype_val (fun a => a.2)).inv
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 hA
  intro a ha
  have h1 := PreconnectedSpace.constant this hF (x := ⟨a, ha⟩) (y := ⟨a0, h0⟩)
  have h2 : f a * (g a)⁻¹ = f a0 * (g a0)⁻¹ := congrArg Subtype.val h1
  rw [e, mul_inv_cancel] at h2
  exact mul_inv_eq_one.1 h2

lemma descend {C X Q : Type} [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace Q]
    [CompactSpace C] [T2Space X] [Nonempty Q] (m : C → X) (hm : Continuous m) (f : C → Q)
    (hf : Continuous f) (h : ∀ a b, m a = m b → f a = f b) :
    ∃ F : X → Q, ContinuousOn F (Set.range m) ∧ ∀ a, F (m a) = f a := by
  classical
  let F := Function.extend m f (fun _ => Classical.arbitrary Q)
  have hF : ∀ a, F (m a) = f a := fun a =>
    Function.FactorsThrough.extend_apply (fun a b => h a b) _ a
  refine ⟨F, ?_, hF⟩
  rw [continuousOn_iff_continuous_restrict]
  have hc : Continuous (Set.rangeFactorization m) := hm.subtype_mk _
  have hq : IsQuotientMap (Set.rangeFactorization m) :=
    hc.isClosedMap.isQuotientMap hc Set.rangeFactorization_surjective
  rw [hq.continuous_iff]
  convert hf using 1
  funext a
  exact hF a

section rotsec
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def rot (i j : ι) (t : ℝ) : Matrix ι ι ℝ := Matrix.of fun a b =>
  (1 : Matrix ι ι ℝ) a b + (Real.cos t - 1) * ((if a = i ∧ b = i then 1 else 0) +
    (if a = j ∧ b = j then 1 else 0)) + Real.sin t * ((if a = j ∧ b = i then 1 else 0) -
    (if a = i ∧ b = j then 1 else 0))

lemma mul_rot (A : Matrix ι ι ℝ) (i j : ι) (t : ℝ) (a b : ι) :
    (A * rot i j t) a b = A a b + (Real.cos t - 1) * ((if b = i then A a i else 0) +
    (if b = j then A a j else 0)) + Real.sin t * ((if b = i then A a j else 0) -
    (if b = j then A a i else 0)) := by
  simp only [rot, Matrix.mul_apply, Matrix.of_apply, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Matrix.one_apply, ite_and]
  by_cases h1 : b = i
  · subst h1
    by_cases h2 : b = j
    · subst h2; simp; ring
    · simp [h2]; ring
  · by_cases h2 : b = j
    · subst h2; simp [h1]; ring
    · simp [h1, h2]

lemma mul_rot_i (A : Matrix ι ι ℝ) {i j : ι} (h : i ≠ j) (t : ℝ) (a : ι) :
    (A * rot i j t) a i = Real.cos t * A a i + Real.sin t * A a j := by
  rw [mul_rot]; simp [h]; ring

lemma mul_rot_j (A : Matrix ι ι ℝ) {i j : ι} (h : i ≠ j) (t : ℝ) (a : ι) :
    (A * rot i j t) a j = Real.cos t * A a j - Real.sin t * A a i := by
  rw [mul_rot]; simp [h.symm]; ring

lemma mul_rot_o (A : Matrix ι ι ℝ) {i j l : ι} (h : l ≠ i) (h' : l ≠ j) (t : ℝ) (a : ι) :
    (A * rot i j t) a l = A a l := by
  rw [mul_rot]; simp [h, h']

lemma rot_i {i j : ι} (h : i ≠ j) (t : ℝ) (a : ι) :
    rot i j t a i = Real.cos t * (1 : Matrix ι ι ℝ) a i + Real.sin t * (1 : Matrix ι ι ℝ) a j := by
  rw [← mul_rot_i 1 h, one_mul]

lemma rot_j {i j : ι} (h : i ≠ j) (t : ℝ) (a : ι) :
    rot i j t a j = Real.cos t * (1 : Matrix ι ι ℝ) a j - Real.sin t * (1 : Matrix ι ι ℝ) a i := by
  rw [← mul_rot_j 1 h, one_mul]

lemma rot_o {i j l : ι} (h : l ≠ i) (h' : l ≠ j) (t : ℝ) (a : ι) :
    rot i j t a l = (1 : Matrix ι ι ℝ) a l := by
  rw [← mul_rot_o 1 h h' t, one_mul]

lemma rot_add {i j : ι} (h : i ≠ j) (s t : ℝ) : rot i j s * rot i j t = rot i j (s + t) := by
  ext a b
  by_cases h1 : b = i
  · subst h1; rw [mul_rot_i _ h, rot_i h, rot_j h, rot_i h, Real.cos_add, Real.sin_add]; ring
  by_cases h2 : b = j
  · subst h2; rw [mul_rot_j _ h, rot_i h, rot_j h, rot_j h, Real.cos_add, Real.sin_add]; ring
  · rw [mul_rot_o _ h1 h2, rot_o h1 h2, rot_o h1 h2]

lemma rot_zero (i j : ι) : rot i j 0 = 1 := by ext a b; simp [rot]

lemma rot_two_pi (i j : ι) : rot i j (2 * Real.pi) = 1 := by ext a b; simp [rot]

lemma rot_transpose (i j : ι) (t : ℝ) : (rot i j t)ᵀ = rot i j (-t) := by
  ext a b
  simp only [rot, Matrix.transpose_apply, Matrix.of_apply, Real.cos_neg, Real.sin_neg,
    Matrix.one_apply, and_comm, eq_comm (a := a) (b := b)]
  ring

lemma rot_cont (i j : ι) : Continuous (rot i j) := by
  refine continuous_matrix fun a b => ?_
  simp only [rot, Matrix.of_apply]
  fun_prop

def SO (S : Set ι) : Set (Matrix ι ι ℝ) :=
  {g | gᵀ * g = 1 ∧ g.det = 1 ∧ ∀ j, j ∉ S → ∀ i, g i j = (1 : Matrix ι ι ℝ) i j}

lemma SO.one (S : Set ι) : (1 : Matrix ι ι ℝ) ∈ SO S := by
  refine ⟨by simp, by simp, fun _ _ _ => rfl⟩

lemma col_mul {g h : Matrix ι ι ℝ} {j l : ι} (hh : ∀ i, h i j = (1 : Matrix ι ι ℝ) i l) (i : ι) :
    (g * h) i j = g i l := by
  rw [Matrix.mul_apply]
  simp only [hh, Matrix.one_apply]
  simp

lemma _root_.Membership.mem.mul {S : Set ι} {g h : Matrix ι ι ℝ} (hg : g ∈ SO S) (hh : h ∈ SO S) : g * h ∈ SO S := by
  refine ⟨?_, by rw [Matrix.det_mul, hg.2.1, hh.2.1, one_mul], fun j hj i => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, hg.1, Matrix.one_mul, hh.1]
  · rw [col_mul (hh.2.2 j hj), hg.2.2 j hj]

lemma _root_.Membership.mem.tr {S : Set ι} {g : Matrix ι ι ℝ} (hg : g ∈ SO S) : gᵀ ∈ SO S := by
  refine ⟨?_, by rw [Matrix.det_transpose, hg.2.1], fun j hj i => ?_⟩
  · rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 hg.1
  · rw [← col_mul (g := gᵀ) (hg.2.2 j hj), hg.1]

lemma _root_.Membership.mem.mul_tr {S : Set ι} {g : Matrix ι ι ℝ} (hg : g ∈ SO S) : g * gᵀ = 1 :=
  mul_eq_one_comm.1 hg.1

lemma SO.mono {S S' : Set ι} (h : S ⊆ S') : SO S ⊆ SO S' :=
  fun _ hg => ⟨hg.1, hg.2.1, fun j hj => hg.2.2 j (fun h' => hj (h h'))⟩

lemma SO.rot {S : Set ι} {i j : ι} (h : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) (t : ℝ) :
    rot i j t ∈ SO S := by
  have ho : ∀ t, (P_mo_391321_R1_H2.rot i j t)ᵀ * P_mo_391321_R1_H2.rot i j t = 1 := fun t => by
    rw [rot_transpose, rot_add h, neg_add_cancel, rot_zero]
  refine ⟨ho t, ?_, fun l hl a => rot_o (fun e : l = i => hl (e ▸ hi)) (fun e : l = j => hl (e ▸ hj)) t a⟩
  have h2 := congrArg Matrix.det (ho (t / 2))
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← Matrix.det_mul, rot_add h,
    add_halves] at h2
  exact h2

lemma colsum {S : Set ι} {g : Matrix ι ι ℝ} (hg : g ∈ SO S) (j : ι) :
    ∑ l, g l j * g l j = 1 := by
  have h := congrFun (congrFun hg.1 j) j
  rw [Matrix.mul_apply] at h
  simpa using h

lemma SO.compact (S : Set ι) : IsCompact (SO S) := by
  have hcl : IsClosed (SO S) := by
    have : SO S = {g : Matrix ι ι ℝ | gᵀ * g = 1} ∩ ({g | g.det = 1} ∩
        ⋂ j, ⋂ (_ : j ∉ S), ⋂ i, {g | g i j = (1 : Matrix ι ι ℝ) i j}) := by
      ext g; simp [SO]
    rw [this]
    refine (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_)
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_eq (by fun_prop) (by fun_prop)
  have hK : IsCompact (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι =>
      Set.Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset hcl ?_
  intro g hg i _ j _
  have h := colsum hg j
  have h1 : g i j * g i j ≤ ∑ x, g x j * g x j :=
    Finset.single_le_sum (f := fun x => g x j * g x j) (fun x _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  constructor <;> nlinarith

lemma SO.single {j : ι} {g : Matrix ι ι ℝ} (hg : g ∈ SO {j}) : g = 1 := by
  have hd : g = Matrix.diagonal (fun i => if i = j then g j j else 1) := by
    ext a b
    by_cases hb : b = j
    · by_cases ha : a = j
      · subst hb; subst ha; simp
      · have := hg.tr.2.2 a ha b
        rw [Matrix.transpose_apply] at this
        rw [this, Matrix.diagonal_apply, Matrix.one_apply]
        subst hb; simp [ha, eq_comm]
    · rw [hg.2.2 b hb a, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [hb]
      · simp [hab]
  have h1 := hg.2.1
  rw [hd, Matrix.det_diagonal] at h1
  simp at h1
  rw [hd, h1]; simp

def Tr (S : Set ι) : Prop := ∀ i ∈ S, ∀ v : ι → ℝ, (∑ l, v l * v l = 1) → (∀ l, l ∉ S → v l = 0) →
  ∃ k ∈ SO S, ∀ l, k l i = v l

lemma colj {S : Set ι} {i j : ι} (hi : i ∈ S) (hj : j ∉ S) (hT : Tr S) (v : ι → ℝ)
    (h1 : ∑ l, v l * v l = 1) (h2 : ∀ l, l ∉ insert j S → v l = 0) :
    ∃ k ∈ SO S, ∃ b ∈ Set.Icc 0 Real.pi, ∀ l, (k * rot i j b) l j = v l := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have hs : v j * v j + ∑ l ∈ Finset.univ.erase j, v l * v l = 1 := by
    rw [← h1]; exact Finset.add_sum_erase _ (fun l => v l * v l) (Finset.mem_univ j)
  have hnn : 0 ≤ ∑ l ∈ Finset.univ.erase j, v l * v l :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hv1 : -1 ≤ v j := by nlinarith
  have hv2 : v j ≤ 1 := by nlinarith
  have hc : Real.cos (Real.arccos (v j)) = v j := Real.cos_arccos hv1 hv2
  have hsc := Real.sin_sq_add_cos_sq (Real.arccos (v j))
  rw [hc] at hsc
  set b := Real.arccos (v j) with hb
  have key : ∃ u : ι → ℝ, (∑ l, u l * u l = 1) ∧ (∀ l, l ∉ S → u l = 0) ∧
      ∀ l, v l = v j * (1 : Matrix ι ι ℝ) l j - Real.sin b * u l := by
    by_cases h0 : Real.sin b = 0
    · refine ⟨fun l => (1 : Matrix ι ι ℝ) l i, by simp [Matrix.one_apply], fun l hl => ?_,
        fun l => ?_⟩
      · exact Matrix.one_apply_ne (fun e => hl (e ▸ hi))
      · rw [h0]
        by_cases hl : l = j
        · subst hl; simp
        · have hz : ∑ l ∈ Finset.univ.erase j, v l * v l = 0 := by rw [h0] at hsc; nlinarith
          rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)] at hz
          have := hz l (by simp [hl])
          simp [hl, mul_self_eq_zero.1 this]
    · refine ⟨fun l => if l = j then 0 else - v l / Real.sin b, ?_, fun l hl => ?_, fun l => ?_⟩
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have : ∑ l ∈ Finset.univ.erase j, ((if l = j then 0 else - v l / Real.sin b) *
            (if l = j then 0 else - v l / Real.sin b)) =
            (∑ l ∈ Finset.univ.erase j, v l * v l) / (Real.sin b) ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [if_neg (Finset.ne_of_mem_erase hl)]; field_simp
        rw [this]; simp
        rw [div_eq_one_iff_eq (by positivity)]; nlinarith
      · by_cases hl' : l = j
        · simp [hl']
        · simp only [hl', if_false]
          rw [h2 l (by simp [hl', hl])]; simp
      · by_cases hl : l = j
        · subst hl; simp
        · simp only [hl, if_false, Matrix.one_apply_ne hl]; field_simp; ring
  obtain ⟨u, hu1, hu2, hu3⟩ := key
  obtain ⟨k, hk, hk'⟩ := hT i hi u hu1 hu2
  refine ⟨k, hk, b, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, fun l => ?_⟩
  rw [mul_rot_j _ hij, hk' l, hk.2.2 j hj l, hu3 l, hc]

lemma kak {S : Set ι} {i j : ι} (hi : i ∈ S) (hj : j ∉ S) (hT : Tr S) {g : Matrix ι ι ℝ}
    (hg : g ∈ SO (insert j S)) : ∃ k ∈ SO S, ∃ b ∈ Set.Icc 0 Real.pi, ∃ k' ∈ SO S,
      k * rot i j b * k' = g := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  obtain ⟨k, hk, b, hb, h⟩ := colj hi hj hT (fun l => g l j) (colsum hg j) (fun l hl => by
    have := hg.tr.2.2 l hl j
    rw [Matrix.transpose_apply] at this
    rw [this]; exact Matrix.one_apply_ne (fun e => hl (e ▸ Set.mem_insert _ _)))
  have hm : k * rot i j b ∈ SO (insert j S) := (SO.mono (Set.subset_insert _ _) hk).mul
    (SO.rot hij (Set.mem_insert_of_mem _ hi) (Set.mem_insert _ _) b)
  have hh := hm.tr.mul hg
  refine ⟨k, hk, b, hb, (k * rot i j b)ᵀ * g, ⟨hh.1, hh.2.1, fun l hl a => ?_⟩, ?_⟩
  · by_cases hlj : l = j
    · subst hlj
      rw [← hm.1, Matrix.mul_apply, Matrix.mul_apply]
      simp only [h]
    · exact hh.2.2 l (by simp [hlj, hl]) a
  · rw [← Matrix.mul_assoc, hm.mul_tr, Matrix.one_mul]

lemma Tr.step {S : Set ι} {i j : ι} (hi : i ∈ S) (hj : j ∉ S) (hT : Tr S) : Tr (insert j S) := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have H : ∀ v : ι → ℝ, (∑ l, v l * v l = 1) → (∀ l, l ∉ insert j S → v l = 0) →
      ∃ k ∈ SO (insert j S), ∀ l, k l j = v l := fun v h1 h2 => by
    obtain ⟨k, hk, b, hb, h⟩ := colj hi hj hT v h1 h2
    exact ⟨_, (SO.mono (Set.subset_insert _ _) hk).mul
      (SO.rot hij (Set.mem_insert_of_mem _ hi) (Set.mem_insert _ _) b), h⟩
  intro a ha v h1 h2
  obtain ⟨p, hp, hp'⟩ := H v h1 h2
  obtain ⟨q, hq, hq'⟩ := H (fun l => (1 : Matrix ι ι ℝ) l a) (by simp [Matrix.one_apply])
    (fun l hl => Matrix.one_apply_ne (fun e => hl (e ▸ ha)))
  refine ⟨p * qᵀ, hp.mul hq.tr, fun l => ?_⟩
  rw [col_mul (l := j), hp']
  intro m
  rw [← col_mul (g := qᵀ) hq' m, hq.1]

lemma conn_step {S : Set ι} {i j : ι} (hi : i ∈ S) (hj : j ∉ S) (hT : Tr S)
    (hc : IsPreconnected (SO S)) : IsPreconnected (SO (insert j S)) := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have : SO (insert j S) = (fun x : Matrix ι ι ℝ × ℝ × Matrix ι ι ℝ => x.1 * rot i j x.2.1 * x.2.2) ''
      (SO S ×ˢ (Set.Icc 0 Real.pi ×ˢ SO S)) := by
    ext g
    constructor
    · intro hg
      obtain ⟨k, hk, b, hb, k', hk', e⟩ := kak hi hj hT hg
      exact ⟨(k, b, k'), ⟨hk, hb, hk'⟩, e⟩
    · rintro ⟨⟨k, b, k'⟩, ⟨hk, hb, hk'⟩, rfl⟩
      exact ((SO.mono (Set.subset_insert _ _) hk).mul (SO.rot hij (Set.mem_insert_of_mem _ hi)
        (Set.mem_insert _ _) b)).mul (SO.mono (Set.subset_insert _ _) hk')
  rw [this]
  refine (hc.prod (isPreconnected_Icc.prod hc)).image _ (Continuous.continuousOn ?_)
  exact
    ((continuous_fst.mul ((rot_cont i j).comp (by fun_prop))).mul (by fun_prop))

end rotsec
section lift
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Lf {Q B : Type} [Group Q] [TopologicalSpace Q] [Group B] (π : Q →* B)
    (φ : Matrix ι ι ℝ → B) (S : Set ι) : Prop :=
  ∃ Φ : Matrix ι ι ℝ → Q, ContinuousOn Φ (SO S) ∧ (∀ g ∈ SO S, π (Φ g) = φ g) ∧ Φ 1 = 1

lemma Lf.mul {Q B : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group B]
    {π : Q →* B} {φ : Matrix ι ι ℝ → B} {S : Set ι} (hD : DiscreteTopology π.ker)
    (hc : IsPreconnected (SO S))
    (hφ : ∀ g ∈ SO S, ∀ h ∈ SO S, φ (g * h) = φ g * φ h) {Φ : Matrix ι ι ℝ → Q}
    (h1 : ContinuousOn Φ (SO S)) (h2 : ∀ g ∈ SO S, π (Φ g) = φ g) (h3 : Φ 1 = 1) :
    ∀ g ∈ SO S, ∀ h ∈ SO S, Φ (g * h) = Φ g * Φ h := by
  intro g hg h hh
  exact uniq π hD (A := SO S ×ˢ SO S) (hc.prod hc) (f := fun x => Φ (x.1 * x.2))
    (g := fun x => Φ x.1 * Φ x.2)
    (h1.comp (by fun_prop) (fun x hx => hx.1.mul hx.2))
    ((h1.comp continuousOn_fst (fun x hx => hx.1)).mul
      (h1.comp continuousOn_snd (fun x hx => hx.2)))
    (fun x hx => by rw [map_mul, h2 _ (hx.1.mul hx.2), h2 _ hx.1, h2 _ hx.2, hφ _ hx.1 _ hx.2])
    (a0 := (1, 1)) ⟨SO.one S, SO.one S⟩ (by simp [h3]) (g, h) ⟨hg, hh⟩

lemma circ {x y : ℝ} (h : x * x + y * y = 1) :
    ∃ t ∈ Set.Icc 0 (2 * Real.pi), Real.cos t = x ∧ Real.sin t = y := by
  have h1 : -1 ≤ x := by nlinarith
  have h2 : x ≤ 1 := by nlinarith
  have hp := Real.pi_pos
  have a1 := Real.arccos_nonneg x
  have a2 := Real.arccos_le_pi x
  have hs : √(1 - x ^ 2) = |y| := by
    rw [show 1 - x ^ 2 = y ^ 2 by nlinarith]; exact Real.sqrt_sq_eq_abs y
  rcases le_total 0 y with hy | hy
  · refine ⟨Real.arccos x, ⟨a1, by linarith⟩, Real.cos_arccos h1 h2, ?_⟩
    rw [Real.sin_arccos, hs, abs_of_nonneg hy]
  · refine ⟨2 * Real.pi - Real.arccos x, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_two_pi_sub, Real.cos_arccos h1 h2]
    · rw [Real.sin_two_pi_sub, Real.sin_arccos, hs, abs_of_nonpos hy, neg_neg]

lemma pair_eq {i j : ι} (h : i ≠ j) {g : Matrix ι ι ℝ} (hg : g ∈ SO ({i, j} : Set ι)) :
    ∃ t ∈ Set.Icc 0 (2 * Real.pi), rot i j t = g := by
  have hrow : ∀ l, l ∉ ({i, j} : Set ι) → g l i = 0 := fun l hl => by
    have := hg.tr.2.2 l hl i
    rw [Matrix.transpose_apply] at this
    rw [this]; exact Matrix.one_apply_ne (fun e => hl (by simp [← e]))
  have hc := colsum hg i
  rw [← Finset.sum_subset (Finset.subset_univ {i, j}) (fun l _ hl => by
    rw [hrow l (by simpa using hl), mul_zero]), Finset.sum_pair h] at hc
  obtain ⟨t, ht, h1, h2⟩ := circ hc
  refine ⟨t, ht, ?_⟩
  have hr : rot i j t ∈ SO ({i, j} : Set ι) := SO.rot h (by simp) (by simp) t
  have hcol : ∀ l, g l i = rot i j t l i := fun l => by
    rw [rot_i h, h1, h2]
    by_cases hl : l = i
    · subst hl; simp [h]
    by_cases hl' : l = j
    · subst hl'; simp [h.symm]
    · rw [hrow l (by simp [hl, hl'])]; simp [hl, hl']
  have hh := hr.tr.mul hg
  have h1' : (rot i j t)ᵀ * g ∈ SO ({j} : Set ι) := by
    refine ⟨hh.1, hh.2.1, fun l hl a => ?_⟩
    by_cases hli : l = i
    · subst hli
      rw [← hr.1, Matrix.mul_apply, Matrix.mul_apply]
      simp only [hcol]
    · exact hh.2.2 l (by simp only [Set.mem_singleton_iff] at hl; simp [hl, hli]) a
  have := SO.single h1'
  rw [← Matrix.mul_one (rot i j t), ← this, ← Matrix.mul_assoc, hr.mul_tr, Matrix.one_mul]

lemma pair_conn {i j : ι} (h : i ≠ j) : IsPreconnected (SO ({i, j} : Set ι)) := by
  have : SO ({i, j} : Set ι) = Set.range (rot i j) := by
    ext g; constructor
    · intro hg; obtain ⟨t, -, e⟩ := pair_eq h hg; exact ⟨t, e⟩
    · rintro ⟨t, rfl⟩; exact SO.rot h (by simp) (by simp) t
  rw [this]; exact isPreconnected_range (rot_cont i j)

lemma pair_Tr {i j : ι} (h : i ≠ j) : Tr ({i, j} : Set ι) := by
  intro a ha v h1 h2
  rw [← Finset.sum_subset (Finset.subset_univ {i, j}) (fun l _ hl => by
    rw [h2 l (by simpa using hl), mul_zero]), Finset.sum_pair h] at h1
  have hv : ∀ l, v l = v i * (1 : Matrix ι ι ℝ) l i + v j * (1 : Matrix ι ι ℝ) l j := fun l => by
    by_cases hl : l = i
    · subst hl; simp [h]
    by_cases hl' : l = j
    · subst hl'; simp [h.symm]
    · rw [h2 l (by simp [hl, hl'])]; simp [hl, hl']
  rcases ha with rfl | rfl
  · obtain ⟨t, -, e1, e2⟩ := circ h1
    exact ⟨_, SO.rot h (by simp) (by simp) t, fun l => by rw [rot_i h, hv l, e1, e2]⟩
  · obtain ⟨t, -, e1, e2⟩ := circ (x := v a) (y := - v i) (by linarith)
    exact ⟨_, SO.rot h (by simp) (by simp) t, fun l => by rw [rot_j h, hv l, e1, e2]; ring⟩

lemma Lf.base {Q B : Type} [Group Q] [TopologicalSpace Q] [Group B]
    {π : Q →* B} {φ : Matrix ι ι ℝ → B} {i j : ι} (h : i ≠ j) {R : ℝ → Q} (hRc : Continuous R)
    (hR0 : R 0 = 1) (hR : ∀ t, π (R t) = φ (rot i j t)) (hz : R (2 * Real.pi) = 1) :
    Lf π φ ({i, j} : Set ι) := by
  have hp := Real.pi_pos
  obtain ⟨F, hF1, hF2⟩ := descend (C := Set.Icc 0 (2 * Real.pi)) (fun t => rot i j t)
    ((rot_cont i j).comp continuous_subtype_val) (fun t => R t) (by fun_prop) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ e
      have e1 := congrFun (congrFun e i) i
      have e2 := congrFun (congrFun e j) i
      simp only [rot_i h] at e1 e2
      simp [h, h.symm] at e1 e2
      have e3 := Real.Angle.cos_sin_inj e1 e2
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 e3
      simp only
      have k1 : (k : ℝ) < 2 := by
        by_contra hh; rw [not_lt] at hh; nlinarith [ha.1, ha.2, hb.1, hb.2]
      have k2 : (-2 : ℝ) < k := by
        by_contra hh; rw [not_lt] at hh; nlinarith [ha.1, ha.2, hb.1, hb.2]
      have k1' : k < 2 := by exact_mod_cast k1
      have k2' : -2 < k := by exact_mod_cast k2
      have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl | rfl
      · push_cast at hk
        have : a = 0 := by linarith [ha.1, hb.2]
        have : b = 2 * Real.pi := by linarith [ha.1, hb.2]
        subst_vars; rw [hR0, hz]
      · push_cast at hk
        have : a = b := by linarith
        rw [this]
      · push_cast at hk
        have : b = 0 := by linarith [hb.1, ha.2]
        have : a = 2 * Real.pi := by linarith [hb.1, ha.2]
        subst_vars; rw [hR0, hz])
  refine ⟨F, hF1.mono fun g hg => ?_, fun g hg => ?_, ?_⟩
  · obtain ⟨t, ht, e⟩ := pair_eq h hg; exact ⟨⟨t, ht⟩, e⟩
  · obtain ⟨t, ht, rfl⟩ := pair_eq h hg
    rw [← hR]; exact congrArg π (hF2 ⟨t, ht⟩)
  · have := hF2 ⟨0, ⟨le_rfl, by positivity⟩⟩
    simp only [rot_zero, hR0] at this; exact this

lemma rot_comm {S : Set ι} {i j : ι} (hij : i ≠ j) {m : Matrix ι ι ℝ} (hm : m ∈ SO S)
    (hi : i ∉ S) (hj : j ∉ S) (t : ℝ) : m * rot i j t = rot i j t * m := by
  ext a l
  by_cases h1 : l = i
  · subst h1
    rw [mul_rot_i _ hij, col_mul (hm.2.2 l hi), rot_i hij, hm.2.2 l hi, hm.2.2 j hj]
  by_cases h2 : l = j
  · subst h2
    rw [mul_rot_j _ hij, col_mul (hm.2.2 l hj), rot_j hij, hm.2.2 l hj, hm.2.2 i hi]
  have e : (rot i j t * m) a l = (mᵀ * rot i j (-t)) l a := by
    rw [← rot_transpose, ← Matrix.transpose_mul, Matrix.transpose_apply]
  have hr : ∀ x, x ∉ S → m x l = (1 : Matrix ι ι ℝ) l x := fun x hx => by
    rw [← hm.tr.2.2 x hx l, Matrix.transpose_apply]
  rw [mul_rot_o _ h1 h2, e]
  by_cases h3 : a = i
  · subst h3
    rw [mul_rot_i _ hij, hm.tr.2.2 a hi, hm.tr.2.2 j hj, hr a hi]; simp [h1, h2]
  by_cases h4 : a = j
  · subst h4
    rw [mul_rot_j _ hij, hm.tr.2.2 a hj, hm.tr.2.2 i hi, hr a hj]; simp [h1, h2]
  · rw [mul_rot_o _ h3 h4, Matrix.transpose_apply]

lemma Lf.step {Q B : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group B]
    {π : Q →* B} {φ : Matrix ι ι ℝ → B} {S : Set ι} {i j : ι} (hD : DiscreteTopology π.ker)
    (hi : i ∈ S) (hj : j ∉ S) (hc : IsPreconnected (SO S)) (hT : Tr S)
    (hφ : ∀ g ∈ SO (insert j S), ∀ h ∈ SO (insert j S), φ (g * h) = φ g * φ h)
    {R : ℝ → Q} (hRc : Continuous R)
    (hR0 : R 0 = 1) (hR : ∀ t, π (R t) = φ (rot i j t)) (hL : Lf π φ S) :
    Lf π φ (insert j S) := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have hsub : SO S ⊆ SO (insert j S) := SO.mono (Set.subset_insert _ _)
  have hr : ∀ t, rot i j t ∈ SO (insert j S) := fun t =>
    SO.rot hij (Set.mem_insert_of_mem _ hi) (Set.mem_insert _ _) t
  obtain ⟨Φ, h1, h2, h3⟩ := hL
  have hm := Lf.mul hD hc (fun g hg h hh => hφ g (hsub hg) h (hsub hh)) h1 h2 h3
  have : CompactSpace (SO S) := isCompact_iff_compactSpace.1 (SO.compact S)
  have hΦ : Continuous (fun x : SO S => Φ x) :=
    h1.comp_continuous continuous_subtype_val (fun a => a.2)
  have claim : ∀ m ∈ SO S, ∀ m' ∈ SO S, ∀ b ∈ Set.Icc 0 Real.pi,
      m * rot i j b = rot i j b * m' → Φ m * R b = R b * Φ m' := by
    intro m hm1 m' hm2 b hb e
    by_cases hs : Real.sin b = 0
    · by_cases hb0 : b = 0
      · subst hb0
        rw [rot_zero, Matrix.mul_one, Matrix.one_mul] at e
        rw [hR0, e]; simp
      have hbp : b = Real.pi := by
        by_contra hne
        exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hb.1 (Ne.symm hb0))
          (lt_of_le_of_ne hb.2 hne)).ne' hs
      subst hbp
      have hconj : ∀ k ∈ SO S, (rot i j Real.pi)ᵀ * (k * rot i j Real.pi) ∈ SO S := by
        intro k hk
        have hh := (hr Real.pi).tr.mul ((hsub hk).mul (hr Real.pi))
        refine ⟨hh.1, hh.2.1, fun l hl a => ?_⟩
        by_cases hlj : l = j
        · subst hlj
          have : ∀ x, (k * rot i l Real.pi) x l = rot i l Real.pi x l := fun x => by
            rw [mul_rot_j _ hij, rot_j hij, hk.2.2 l hl]; simp
          rw [← (hr Real.pi).1, Matrix.mul_apply, Matrix.mul_apply]
          simp only [this]
        · exact hh.2.2 l (by simp [hlj, hl]) a
      have h4 := uniq π hD hc (f := fun k => Φ k * R Real.pi)
        (g := fun k => R Real.pi * Φ ((rot i j Real.pi)ᵀ * (k * rot i j Real.pi)))
        (h1.mul continuousOn_const)
        (continuousOn_const.mul (h1.comp (by fun_prop) hconj))
        (fun k hk => by
          rw [map_mul, map_mul, h2 k hk, h2 _ (hconj k hk), hR, ← hφ _ (hsub hk) _ (hr _),
            ← hφ _ (hr _) _ (hsub (hconj k hk)), ← Matrix.mul_assoc (rot i j Real.pi),
            (hr Real.pi).mul_tr, Matrix.one_mul])
        (SO.one S) (by simp only [Matrix.one_mul, (hr Real.pi).1, h3, one_mul, mul_one]) m hm1
      rw [h4, e, ← Matrix.mul_assoc, (hr Real.pi).1, Matrix.one_mul]
    · have hmi : ∀ a, m a i = (1 : Matrix ι ι ℝ) a i := fun a => by
        have := congrFun (congrFun e a) j
        rw [mul_rot_j _ hij, col_mul (hm2.2.2 j hj), rot_j hij, hm1.2.2 j hj] at this
        have h5 : Real.sin b * (m a i - (1 : Matrix ι ι ℝ) a i) = 0 := by linarith
        rcases mul_eq_zero.1 h5 with h | h
        · exact absurd h hs
        · linarith
      have hmS : m ∈ SO (S \ {i}) := ⟨hm1.1, hm1.2.1, fun l hl a => by
        by_cases hli : l = i
        · subst hli; exact hmi a
        · exact hm1.2.2 l (fun h => hl ⟨h, hli⟩) a⟩
      have hcm := rot_comm hij hmS (by simp) (fun h => hj h.1)
      have hmm : m = m' := by
        rw [hcm] at e
        have := congrArg (fun x => (rot i j b)ᵀ * x) e
        simpa only [← Matrix.mul_assoc, (hr b).1, Matrix.one_mul] using this
      subst hmm
      exact uniq π hD isPreconnected_univ (f := fun t => Φ m * R t) (g := fun t => R t * Φ m)
        (by fun_prop) (by fun_prop) (fun t _ => by
          rw [map_mul, map_mul, h2 m hm1, hR, ← hφ _ (hsub hm1) _ (hr _),
            ← hφ _ (hr _) _ (hsub hm1), hcm t]) (Set.mem_univ 0) (by simp [hR0]) b (Set.mem_univ b)
  have hent : ∀ k ∈ SO S, ∀ k' ∈ SO S, ∀ b, (k * rot i j b * k') j j = Real.cos b := by
    intro k hk k' hk' b
    have : k j i = (1 : Matrix ι ι ℝ) i j := by rw [← hk.tr.2.2 j hj i, Matrix.transpose_apply]
    rw [col_mul (hk'.2.2 j hj), mul_rot_j _ hij, hk.2.2 j hj, this]; simp [hij]
  obtain ⟨F, hF1, hF2⟩ := descend (C := SO S × Set.Icc 0 Real.pi × SO S)
    (fun x => x.1.1 * rot i j x.2.1.1 * x.2.2.1)
    (((by fun_prop : Continuous fun x : SO S × Set.Icc 0 Real.pi × SO S => x.1.1).mul
      ((rot_cont i j).comp (by fun_prop))).mul (by fun_prop))
    (fun x => Φ x.1 * R x.2.1 * Φ x.2.2)
    (((hΦ.comp continuous_fst).mul (hRc.comp (by fun_prop))).mul (hΦ.comp (by fun_prop))) (by
      rintro ⟨⟨k1, a1⟩, ⟨b, hb⟩, ⟨k2, a2⟩⟩ ⟨⟨k1', a1'⟩, ⟨b', hb'⟩, ⟨k2', a2'⟩⟩ e
      simp only at e ⊢
      have hbb : b = b' := Real.injOn_cos hb hb' (by
        rw [← hent k1 a1 k2 a2 b, ← hent k1' a1' k2' a2' b', e])
      subst hbb
      have e' : k1'ᵀ * k1 * rot i j b = rot i j b * (k2' * k2ᵀ) := by
        have := congrArg (fun x => k1'ᵀ * x * k2ᵀ) e
        calc _ = k1'ᵀ * (k1 * rot i j b * k2) * k2ᵀ := by
              rw [Matrix.mul_assoc _ _ k2ᵀ, Matrix.mul_assoc _ k2, a2.mul_tr, Matrix.mul_one,
                Matrix.mul_assoc]
          _ = _ := this
          _ = _ := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a1'.1, Matrix.one_mul, Matrix.mul_assoc]
      have := claim _ (a1'.tr.mul a1) _ (a2'.mul a2.tr) b hb e'
      have f1 : Φ k1 = Φ k1' * Φ (k1'ᵀ * k1) := by
        rw [← hm _ a1' _ (a1'.tr.mul a1), ← Matrix.mul_assoc, a1'.mul_tr, Matrix.one_mul]
      have f2 : Φ k2' = Φ (k2' * k2ᵀ) * Φ k2 := by
        rw [← hm _ (a2'.mul a2.tr) _ a2, Matrix.mul_assoc, a2.1, Matrix.mul_one]
      rw [f1, f2, mul_assoc (Φ k1'), this]; simp only [mul_assoc])
  refine ⟨F, hF1.mono fun g hg => ?_, fun g hg => ?_, ?_⟩
  · obtain ⟨k, hk, b, hb, k', hk', e⟩ := kak hi hj hT hg
    exact ⟨(⟨k, hk⟩, ⟨b, hb⟩, ⟨k', hk'⟩), e⟩
  · obtain ⟨k, hk, b, hb, k', hk', rfl⟩ := kak hi hj hT hg
    have := hF2 (⟨k, hk⟩, ⟨b, hb⟩, ⟨k', hk'⟩)
    simp only at this
    rw [this, map_mul, map_mul, h2 k hk, h2 k' hk', hR, hφ _ ((hsub hk).mul (hr b)) _ (hsub hk'),
      hφ _ (hsub hk) _ (hr b)]
  · have := hF2 (⟨1, SO.one S⟩, ⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩, ⟨1, SO.one S⟩)
    simp only [rot_zero, hR0, h3, Matrix.mul_one, mul_one] at this; exact this

def Chain (T : Set ι) (i j : ι) : Prop :=
  i ∈ T ∧ j ∈ T ∧ i ≠ j ∧ IsPreconnected (SO T) ∧ Tr T ∧
  ∀ (Q B : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group B]
    (π : Q →* B) (φ : Matrix ι ι ℝ → B), DiscreteTopology π.ker →
    (∀ g ∈ SO T, ∀ h ∈ SO T, φ (g * h) = φ g * φ h) →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ R : ℝ → Q, Continuous R ∧ R 0 = 1 ∧
      ∀ t, π (R t) = φ (rot a b t)) →
    (∀ R : ℝ → Q, Continuous R → R 0 = 1 → (∀ t, π (R t) = φ (rot i j t)) →
      R (2 * Real.pi) = 1) → Lf π φ T

lemma Chain.base {i j : ι} (h : i ≠ j) : Chain ({i, j} : Set ι) i j := by
  refine ⟨by simp, by simp, h, pair_conn h, pair_Tr h, ?_⟩
  intro Q B _ _ _ _ π φ hD hφ hR hz
  obtain ⟨R, r1, r2, r3⟩ := hR i (by simp) j (by simp) h
  exact Lf.base h r1 r2 r3 (hz R r1 r2 r3)

lemma Chain.step {T : Set ι} {i j : ι} (h : Chain T i j) (l : ι) (hl : l ∉ T) :
    Chain (insert l T) i j := by
  obtain ⟨hi, hj, hij, hc, hT, H⟩ := h
  refine ⟨Set.mem_insert_of_mem _ hi, Set.mem_insert_of_mem _ hj, hij, conn_step hi hl hT hc,
    Tr.step hi hl hT, ?_⟩
  intro Q B _ _ _ _ π φ hD hφ hR hz
  have hsub : SO T ⊆ SO (insert l T) := SO.mono (Set.subset_insert _ _)
  obtain ⟨R, r1, r2, r3⟩ := hR i (Set.mem_insert_of_mem _ hi) l (Set.mem_insert _ _)
    (fun e => hl (e ▸ hi))
  exact Lf.step hD hi hl hc hT hφ r1 r2 r3 (H Q B π φ hD
    (fun g hg h hh => hφ g (hsub hg) h (hsub hh))
    (fun a ha b hb => hR a (Set.mem_insert_of_mem _ ha) b (Set.mem_insert_of_mem _ hb)) hz)

end lift
abbrev M7 := Matrix (Fin 7) (Fin 7) ℝ

section sqrtsec
open scoped Matrix.Norms.L2Operator

noncomputable def ff (x : ℝ) : ℝ := (√(max x (1 / 2)))⁻¹

lemma ff_cont : Continuous ff := by
  unfold ff
  refine Continuous.inv₀ (by fun_prop) fun x => ?_
  have : (0 : ℝ) < max x (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  positivity

lemma invsqrt : ∃ N : M7 → M7, ContinuousOn N {S | (S - (1 / 2 : ℝ) • (1 : M7)).PosSemidef} ∧
    N 1 = 1 ∧ ∀ S, (S - (1 / 2 : ℝ) • (1 : M7)).PosSemidef →
      N S * S * N S = 1 ∧ (N S)ᵀ = N S ∧ ∀ X, S * X = X * S → N S * X = X * N S := by
  have hsa : ∀ S : M7, (S - (1 / 2 : ℝ) • (1 : M7)).PosSemidef → IsSelfAdjoint S := by
    intro S hS
    have h1 : (S - (1 / 2 : ℝ) • (1 : M7)).IsHermitian := hS.isHermitian
    have h2 : S.IsHermitian := by
      have h3 : ((1 / 2 : ℝ) • (1 : M7)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
      have := h1.add h3
      rwa [sub_add_cancel] at this
    exact h2
  have hsp : ∀ S : M7, (S - (1 / 2 : ℝ) • (1 : M7)).PosSemidef → ∀ x ∈ spectrum ℝ S, 1 / 2 ≤ x := by
    intro S hS x hx
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ((1 / 2 - x) • (1 : M7)).PosDef := by
      have := Matrix.PosDef.one (n := Fin 7) (R := ℝ)
      exact this.smul (by linarith)
    have h2 := (Matrix.PosDef.posSemidef_add hS h1).isUnit
    have h3 : S - (1 / 2 : ℝ) • (1 : M7) + (1 / 2 - x) • (1 : M7) = -(algebraMap ℝ M7 x - S) := by
      rw [Algebra.algebraMap_eq_smul_one]; module
    rw [h3, IsUnit.neg_iff] at h2
    exact hx h2
  refine ⟨cfc ff, ?_, ?_, fun S hS => ⟨?_, ?_, fun X hX => ?_⟩⟩
  · intro S hS
    have hK : IsCompact (Metric.closedBall (0 : ℝ) (‖S‖ + 1)) := isCompact_closedBall _ _
    have h1 := continuousOn_cfc M7 (p := IsSelfAdjoint) hK ff ff_cont.continuousOn
    have hb : ∀ S' : M7, ‖S'‖ ≤ ‖S‖ + 1 → spectrum ℝ S' ⊆ Metric.closedBall (0 : ℝ) (‖S‖ + 1) :=
      fun S' h => (spectrum.subset_closedBall_norm S').trans (Metric.closedBall_subset_closedBall h)
    have h2 := h1 S ⟨hsa S hS, hb S (by linarith)⟩
    refine h2.mono_of_mem_nhdsWithin ?_
    have hU : {S' : M7 | ‖S'‖ < ‖S‖ + 1} ∈ 𝓝 S :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with S' h3 h4
    exact ⟨hsa S' h4, hb S' (le_of_lt h3)⟩
  · have := cfc_algebraMap (A := M7) (p := IsSelfAdjoint) (1 : ℝ) ff
    rw [map_one] at this
    rw [this]
    have : ff 1 = 1 := by unfold ff; rw [max_eq_left (by norm_num)]; simp
    rw [this, map_one]
  · have hS' := hsa S hS
    have h1 : cfc ff S * S * cfc ff S = cfc (fun x => ff x * x * ff x) S := by
      rw [cfc_mul (fun x => ff x * x) ff S ((ff_cont.mul continuous_id).continuousOn)
        ff_cont.continuousOn, cfc_mul ff (fun x => x) S ff_cont.continuousOn continuousOn_id,
        cfc_id' ℝ S]
    rw [h1, cfc_congr (g := (1 : ℝ → ℝ)), cfc_one ℝ S]
    intro x hx
    have hx' := hsp S hS x hx
    have hx0 : 0 < x := by linarith
    simp only [ff, max_eq_left hx', Pi.one_apply]
    have hs := Real.mul_self_sqrt hx0.le
    have hs0 : √x ≠ 0 := by positivity
    field_simp
    nlinarith
  · have h1 : IsSelfAdjoint (cfc ff S) := cfc_predicate ff S
    have h2 : (cfc ff S)ᴴ = cfc ff S := h1
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h2
  · exact (Commute.cfc_real (show Commute S X from hX) ff)

lemma deform (s : Fin 7 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) : ∃ F : M7 → ℝ → M7,
    ContinuousOn (fun x : M7 × ℝ => F x.1 x.2)
      ({g | gᵀ * diagonal s * g = diagonal s} ×ˢ Set.Icc 0 1) ∧
    ∀ g, gᵀ * diagonal s * g = diagonal s → 
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (F g t)ᵀ * diagonal s * F g t = diagonal s) ∧ F g 1 = g ∧
      F g 0 * diagonal s = diagonal s * F g 0 ∧
      (g * diagonal s = diagonal s * g → ∀ t, F g t = g) := by
  obtain ⟨N, hN1, hN2, hN3⟩ := invsqrt
  have JJ : (diagonal s : M7) * diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; rcases hs i with h | h <;> rw [h] <;> norm_num
  have JT : (diagonal s : M7)ᵀ = diagonal s := Matrix.diagonal_transpose _
  generalize (diagonal s : M7) = J at JJ JT
  have JJ' : ∀ x : M7, J * (J * x) = x := fun x => by rw [← Matrix.mul_assoc, JJ, Matrix.one_mul]
  let D : M7 → ℝ → M7 := fun g t => ((1 + t) / 2) • g + ((1 - t) / 2) • (J * g * J)
  let Z : M7 → ℝ → M7 := fun g t => (D g t)ᵀ * J * D g t * J
  have hD : Continuous fun x : M7 × ℝ => D x.1 x.2 := by unfold D; fun_prop
  have hZ : Continuous fun x : M7 × ℝ => Z x.1 x.2 := by
    unfold Z; exact (((hD.matrix_transpose.mul continuous_const).mul hD).mul continuous_const)
  have hZe : ∀ g, gᵀ * J * g = J → ∀ t, Z g t = (((1 + t) / 2) ^ 2 + ((1 - t) / 2) ^ 2) • (1 : M7) +
      ((1 + t) / 2 * ((1 - t) / 2)) • (gᵀ * g + J * gᵀ * g * J) := by
    intro g hg t
    have H : gᵀ * (J * g) = J := by rw [← Matrix.mul_assoc]; exact hg
    have H' : ∀ x : M7, gᵀ * (J * (g * x)) = J * x := fun x => by
      rw [← Matrix.mul_assoc J, ← Matrix.mul_assoc, H]
    simp only [Z, D, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, JT,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, JJ, JJ', H, H',
      Matrix.mul_one]
    module
  have hP : ∀ g, gᵀ * J * g = J → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Z g t - (1 / 2 : ℝ) • (1 : M7)).PosSemidef := by
    intro g hg t ht
    have e : Z g t - (1 / 2 : ℝ) • (1 : M7) = (t ^ 2 / 2) • (1 : M7) +
        ((1 + t) / 2 * ((1 - t) / 2)) • (gᴴ * g + (g * J)ᴴ * (g * J)) := by
      rw [hZe g hg t]
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, JT,
        Matrix.mul_assoc]
      module
    rw [e]
    have h1 := ht.1
    have h2 := ht.2
    refine (Matrix.PosSemidef.one.smul (by positivity)).add
      (((Matrix.posSemidef_conjTranspose_mul_self _).add
        (Matrix.posSemidef_conjTranspose_mul_self _)).smul ?_)
    have : 0 ≤ 1 - t := by linarith
    positivity
  have hZJ : ∀ g, gᵀ * J * g = J → ∀ t, Z g t * J = J * Z g t := by
    intro g hg t
    rw [hZe g hg t]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, JJ, JJ',
      Matrix.mul_one, Matrix.one_mul]
    module
  refine ⟨fun g t => D g t * N (Z g t), ?_, fun g hg => ⟨fun t ht => ?_, ?_, ?_, fun hc t => ?_⟩⟩
  · exact hD.continuousOn.mul (hN1.comp hZ.continuousOn fun x hx => hP x.1 hx.1 x.2 hx.2)
  · obtain ⟨a1, a2, a3⟩ := hN3 _ (hP g hg t ht)
    have a4 := a3 J (hZJ g hg t)
    have e1 : (D g t)ᵀ * J * D g t = Z g t * J := by
      simp only [Z, Matrix.mul_assoc, JJ, Matrix.mul_one]
    calc (D g t * N (Z g t))ᵀ * J * (D g t * N (Z g t))
        = N (Z g t) * ((D g t)ᵀ * J * D g t) * N (Z g t) := by
          rw [Matrix.transpose_mul, a2]; simp only [Matrix.mul_assoc]
      _ = (N (Z g t) * Z g t * N (Z g t)) * J := by
          rw [e1]; simp only [Matrix.mul_assoc, a4]
      _ = J := by rw [a1, Matrix.one_mul]
  · have e1 : Z g 1 = 1 := by rw [hZe g hg 1]; norm_num
    have e2 : D g 1 = g := by simp only [D]; norm_num
    simp only [e1, e2, hN2, Matrix.mul_one]
  · obtain ⟨a1, a2, a3⟩ := hN3 _ (hP g hg 0 (by simp))
    have a4 := a3 J (hZJ g hg 0)
    have e2 : D g 0 * J = J * D g 0 := by
      simp only [D, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, JJ, JJ',
        Matrix.mul_one]
      module
    simp only
    rw [Matrix.mul_assoc, a4, ← Matrix.mul_assoc, e2, Matrix.mul_assoc]
  · have e2 : D g t = g := by
      simp only [D]
      rw [← hc, Matrix.mul_assoc, JJ, Matrix.mul_one]; module
    have e1 : Z g t = 1 := by
      simp only [Z, e2, hg, JJ]
    simp only [e1, e2, hN2, Matrix.mul_one]

end sqrtsec
section quat
open Quaternion

def qM (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imI * q.imJ - q.re * q.imK),
      2 * (q.imI * q.imK + q.re * q.imJ);
    2 * (q.imI * q.imJ + q.re * q.imK), q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imJ * q.imK - q.re * q.imI);
    2 * (q.imI * q.imK - q.re * q.imJ), 2 * (q.imJ * q.imK + q.re * q.imI),
      q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

lemma qM_mul (p q : ℍ[ℝ]) : qM (p * q) = qM p * qM q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma qM_one : qM 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qM]

lemma qM_cont : Continuous qM := by
  have h1 := Quaternion.continuous_re
  have h2 := Quaternion.continuous_imI
  have h3 := Quaternion.continuous_imJ
  have h4 := Quaternion.continuous_imK
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [qM] <;> simp <;> fun_prop

abbrev S3 := Metric.sphere (0 : ℍ[ℝ]) 1

lemma S3n (q : S3) : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
  have h : ‖q.1‖ = 1 := by simpa using q.2
  have h2 := Quaternion.normSq_eq_norm_mul_self q.1
  rw [h, Quaternion.normSq_def'] at h2
  linarith

noncomputable def th0 : S3 →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun q := qM q.1
  map_one' := qM_one
  map_mul' p q := qM_mul p.1 q.1

noncomputable def th : S3 →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ := th0.toHomUnits

lemma th_cont : Continuous th := by
  rw [Units.continuous_iff]
  refine ⟨qM_cont.comp continuous_subtype_val, ?_⟩
  have : (fun x => ((th x)⁻¹ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ).val) = fun x => qM (x⁻¹ : S3).1 := by
    funext x; rw [← map_inv]; rfl
  rw [this]
  exact qM_cont.comp (continuous_subtype_val.comp continuous_inv)

def ek : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

lemma ek_all : ek.re = 0 ∧ ek.imI = 0 ∧ ek.imJ = 0 ∧ ek.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩

lemma q_ex (q : ℍ[ℝ]) (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) :
    q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
  have h2 := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def', h] at h2
  have h3 := norm_nonneg q
  rw [mem_sphere_zero_iff_norm]
  nlinarith

noncomputable def qk (t : ℝ) : S3 := ⟨⟨Real.cos (t / 2), 0, 0, Real.sin (t / 2)⟩,
  q_ex _ (by
    change Real.cos (t / 2) ^ 2 + 0 ^ 2 + 0 ^ 2 + Real.sin (t / 2) ^ 2 = 1
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)])⟩

noncomputable def qi (t : ℝ) : S3 := ⟨⟨Real.cos (t / 2), Real.sin (t / 2), 0, 0⟩,
  q_ex _ (by
    change Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)])⟩

lemma half (t : ℝ) : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 ∧
    Real.sin t = 2 * (Real.cos (t / 2) * Real.sin (t / 2)) := by
  have h1 := Real.cos_two_mul' (t / 2)
  have h2 := Real.sin_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h1 h2
  exact ⟨h1, by rw [h2]; ring⟩

lemma qk_rot (t : ℝ) : qM (qk t).1 = rot 0 1 t := by
  obtain ⟨h1, h2⟩ := half t
  have h3 := Real.sin_sq_add_cos_sq (t / 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qM, qk, rot, h1, h2] <;> nlinarith

lemma qi_rot (t : ℝ) : qM (qi t).1 = rot 1 2 t := by
  obtain ⟨h1, h2⟩ := half t
  have h3 := Real.sin_sq_add_cos_sq (t / 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qM, qi, rot, h1, h2] <;> nlinarith

lemma qk_cont : Continuous qk := by
  refine Continuous.subtype_mk ?_ _
  have : (fun t : ℝ => (⟨Real.cos (t / 2), 0, 0, Real.sin (t / 2)⟩ : ℍ[ℝ])) = fun t =>
      (Real.cos (t / 2)) • (1 : ℍ[ℝ]) + (Real.sin (t / 2)) • ek := by
    funext t; obtain ⟨e1, e2, e3, e4⟩ := ek_all; ext <;> simp [e1, e2, e3, e4]
  rw [this]; fun_prop

lemma so3_surj {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g ∈ SO (Set.univ : Set (Fin 3))) :
    ∃ q : S3, qM q.1 = g := by
  have hu : (Set.univ : Set (Fin 3)) = insert 2 {0, 1} := by ext x; fin_cases x <;> simp
  rw [hu] at hg
  obtain ⟨k, hk, b, -, k', hk', rfl⟩ := kak (i := 1) (j := 2) (by simp) (by simp)
    (pair_Tr (by decide)) hg
  obtain ⟨t, -, rfl⟩ := pair_eq (by decide) hk
  obtain ⟨t', -, rfl⟩ := pair_eq (by decide) hk'
  refine ⟨qk t * qi b * qk t', ?_⟩
  change qM ((qk t).1 * (qi b).1 * (qk t').1) = _
  rw [qM_mul, qM_mul, qk_rot, qk_rot, qi_rot]

lemma th_ker_disc : DiscreteTopology th.rangeRestrict.ker := by
  have : Finite th.rangeRestrict.ker := by
    have hf : ({1, -1} : Set ℍ[ℝ]).Finite := by simp
    have := hf.to_subtype
    refine Finite.of_injective (β := ({1, -1} : Set ℍ[ℝ])) (fun x => ⟨x.1.1, ?_⟩) ?_
    · have h0 : th x.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 x.2)
      have h : qM x.1.1 = 1 := congrArg Units.val h0
      have hn := S3n x.1
      have a1 := congrFun (congrFun h 0) 0
      have a2 := congrFun (congrFun h 1) 1
      simp [qM] at a1 a2
      have b3 : x.1.1.imJ ^ 2 = 0 := by nlinarith [sq_nonneg x.1.1.imJ, sq_nonneg x.1.1.imK]
      have b4 : x.1.1.imK ^ 2 = 0 := by nlinarith [sq_nonneg x.1.1.imJ, sq_nonneg x.1.1.imK]
      have b2 : x.1.1.imI ^ 2 = 0 := by nlinarith [sq_nonneg x.1.1.imI, sq_nonneg x.1.1.imK]
      have b1 : x.1.1.re ^ 2 = 1 := by linarith
      have c2 := pow_eq_zero_iff (two_ne_zero) |>.1 b2
      have c3 := pow_eq_zero_iff (two_ne_zero) |>.1 b3
      have c4 := pow_eq_zero_iff (two_ne_zero) |>.1 b4
      have b5 : (x.1.1.re - 1) * (x.1.1.re + 1) = 0 := by linear_combination b1
      rcases (mul_eq_zero.1 b5).imp (fun e => (by linarith : x.1.1.re = 1))
        (fun e => (by linarith : x.1.1.re = -1)) with h | h
      · left; ext <;> simp [h, c2, c3, c4]
      · right; rw [Set.mem_singleton_iff]; ext <;> simp [h, c2, c3, c4]
    · intro x y h
      have h1 : x.1.1 = y.1.1 := congrArg (fun z : ({1, -1} : Set ℍ[ℝ]) => z.1) h
      exact Subtype.ext (Subtype.ext h1)
  infer_instance

lemma no_loop {G : Type} [TopologicalSpace G] [SimplyConnectedSpace G]
    [LocallyPathConnectedSpace G] (r : G → Matrix (Fin 3) (Fin 3) ℝ) (hr : Continuous r)
    (hrS : ∀ g, r g ∈ SO (Set.univ : Set (Fin 3))) (Y : ℝ → G) (hY : Continuous Y)
    (hYr : ∀ t, r (Y t) = rot 0 1 t) : Y 0 ≠ Y (2 * Real.pi) := by
  intro heq
  have hD := th_ker_disc
  have hc : Continuous th.rangeRestrict := th_cont.subtype_mk _
  have hq : IsQuotientMap th.rangeRestrict :=
    hc.isClosedMap.isQuotientMap hc th.rangeRestrict_surjective
  have hcov : IsCoveringMap th.rangeRestrict :=
    (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom ⟨hD⟩).isCoveringMap
  let u : G → (Matrix (Fin 3) (Fin 3) ℝ)ˣ := fun g =>
    ⟨r g, (r g)ᵀ, (hrS g).mul_tr, (hrS g).1⟩
  have hu : Continuous u := by
    rw [Units.continuous_iff]; exact ⟨hr, hr.matrix_transpose⟩
  have hur : ∀ g, u g ∈ th.range := fun g => by
    obtain ⟨q, hq⟩ := so3_surj (hrS g)
    exact ⟨q, Units.ext hq⟩
  let f : C(G, th.range) := ⟨fun g => ⟨u g, hur g⟩, hu.subtype_mk _⟩
  have h1 : th.rangeRestrict 1 = f (Y 0) := by
    refine Subtype.ext (Units.ext ?_)
    change qM 1 = r (Y 0)
    rw [hYr, rot_zero, qM_one]
  obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f (Y 0) 1 h1
  have h2 := uniq th.rangeRestrict hD isPreconnected_univ (f := fun t => F (Y t)) (g := qk)
    (F.continuous.comp hY).continuousOn qk_cont.continuousOn (fun t _ => by
      rw [show th.rangeRestrict (F (Y t)) = f (Y t) from congrFun hF2 (Y t)]
      refine Subtype.ext (Units.ext ?_)
      change r (Y t) = qM (qk t).1
      rw [hYr, qk_rot]) (Set.mem_univ 0) (by
      simp only [hF1]
      refine Subtype.ext ?_
      change (1 : ℍ[ℝ]) = _
      ext <;> simp [qk]) (2 * Real.pi) (Set.mem_univ _)
  simp only [← heq, hF1] at h2
  have h3 : (1 : ℍ[ℝ]).re = (qk (2 * Real.pi)).1.re := congrArg (fun q : S3 => q.1.re) h2
  simp [qk] at h3
  norm_num at h3

end quat
section core

lemma diag_SO {T : Set (Fin 7)} {s : Fin 7 → ℝ} (hs : ∀ a ∈ T, ∀ b ∈ T, s a = s b) {g : M7}
    (hg : g ∈ SO T) : gᵀ * diagonal s * g = diagonal s := by
  have : diagonal s * g = g * diagonal s := by
    ext a b
    rw [diagonal_mul, mul_diagonal]
    by_cases hb : b ∈ T
    · by_cases ha : a ∈ T
      · rw [hs a ha b hb, mul_comm]
      · have := hg.tr.2.2 a ha b
        rw [transpose_apply] at this
        rw [this]
        by_cases e : b = a
        · subst e; ring
        · rw [one_apply_ne e]; ring
    · rw [hg.2.2 b hb a]
      by_cases e : a = b
      · subst e; ring
      · rw [one_apply_ne e]; ring
  rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, hg.1, Matrix.one_mul]

lemma rot_conj {i j l : Fin 7} (h1 : i ≠ j) (h2 : l ≠ i) (h3 : l ≠ j) (t : ℝ) :
    rot j l Real.pi * rot i j t = rot i j (-t) * rot j l Real.pi := by
  ext a b
  by_cases b1 : b = i
  · subst b1
    rw [mul_rot_i _ h1, mul_rot_o _ h1 h2.symm, rot_o h1 h2.symm, rot_i h3.symm, rot_i h1]
    simp
  by_cases b2 : b = j
  · subst b2
    rw [mul_rot_j _ h1, mul_rot_i _ h3.symm, rot_i h3.symm, rot_o h1 h2.symm, rot_j h1]
    simp; ring
  by_cases b3 : b = l
  · subst b3
    rw [mul_rot_o _ h2 h3, mul_rot_j _ h3.symm, rot_j h3.symm, rot_o h2 h3]
    simp
  · rw [mul_rot_o _ b1 b2, mul_rot_o _ b2 b3, rot_o b2 b3, rot_o b1 b2]

/-- A block of an orthogonal matrix commuting with the diagonal idempotent `e`. -/
noncomputable def blk (e : Fin 7 → ℝ) (m : M7) : M7 := diagonal e * m + diagonal (1 - e)

lemma blk_one (e : Fin 7 → ℝ) : blk e 1 = 1 := by
  rw [blk, Matrix.mul_one, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1; funext i; simp

lemma blk_orth {e : Fin 7 → ℝ} (he : ∀ i, e i * e i = e i) {m : M7}
    (hm : mᵀ * m = 1) (hc : m * diagonal e = diagonal e * m) : (blk e m)ᵀ * blk e m = 1 := by
  have e1 : (diagonal e : M7) * diagonal e = diagonal e := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; exact he i
  have e2 : (diagonal (1 - e) : M7) = 1 - diagonal e := by
    ext a b; by_cases h : a = b
    · subst h; simp
    · simp [h]
  have hc' : diagonal e * mᵀ = mᵀ * diagonal e := by
    have := congrArg Matrix.transpose hc
    rwa [transpose_mul, transpose_mul, diagonal_transpose] at this
  rw [blk, e2, transpose_add, transpose_sub, transpose_mul, diagonal_transpose, transpose_one]
  have t1 : mᵀ * diagonal e * (diagonal e * m) = diagonal e := by
    rw [← hc', Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc mᵀ, hm, Matrix.one_mul, e1]
  have t2 : mᵀ * diagonal e * (1 - diagonal e) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc, e1, Matrix.mul_one, sub_self]
  have t3 : (1 - diagonal e) * (diagonal e * m) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.sub_mul, e1, Matrix.one_mul, sub_self, Matrix.zero_mul]
  have t4 : ((1 : M7) - diagonal e) * (1 - diagonal e) = 1 - diagonal e := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.one_mul, Matrix.mul_one]; abel
  rw [add_mul, mul_add, mul_add, t1, t2, t3, t4]; abel

lemma blk_col {e : Fin 7 → ℝ} {m : M7} (hc : m * diagonal e = diagonal e * m) {j : Fin 7}
    (hj : e j = 0) (i : Fin 7) : blk e m i j = (1 : M7) i j := by
  rw [blk, ← hc, Matrix.add_apply, mul_diagonal, hj, mul_zero, zero_add]
  by_cases h : i = j
  · subst h; simp [hj]
  · simp [h]

lemma blk_mul {e : Fin 7 → ℝ} (he : ∀ i, e i * e i = e i) {m : M7}
    (hc : m * diagonal e = diagonal e * m) : blk e m * blk (1 - e) m = m := by
  have e1 : (diagonal e : M7) * diagonal e = diagonal e := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; exact he i
  have e2 : (diagonal (1 - e) : M7) = 1 - diagonal e := by
    ext a b; by_cases h : a = b
    · subst h; simp
    · simp [h]
  rw [blk, blk, sub_sub_cancel, e2, ← hc]
  have t1 : m * diagonal e * ((1 - diagonal e) * m) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal e), Matrix.mul_sub, e1, Matrix.mul_one,
      sub_self, Matrix.zero_mul, Matrix.mul_zero]
  have t2 : m * diagonal e * diagonal e = m * diagonal e := by rw [Matrix.mul_assoc, e1]
  have t3 : ((1 : M7) - diagonal e) * ((1 - diagonal e) * m) = m - diagonal e * m := by
    rw [← Matrix.mul_assoc]
    have : ((1 : M7) - diagonal e) * (1 - diagonal e) = 1 - diagonal e := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.one_mul, Matrix.mul_one]; abel
    rw [this, Matrix.sub_mul, Matrix.one_mul]
  have t4 : ((1 : M7) - diagonal e) * diagonal e = 0 := by
    rw [Matrix.sub_mul, e1, Matrix.one_mul, sub_self]
  rw [add_mul, mul_add, mul_add, t1, t2, t3, t4, hc]; abel

lemma chain_all : Chain (Set.univ : Set (Fin 7)) 0 1 := by
  have h := (((((Chain.base (i := (0 : Fin 7)) (j := 1) (by decide)).step 2 (by simp)).step 3
    (by simp)).step 4 (by simp)).step 5 (by simp)).step 6 (by simp)
  have e : (Set.univ : Set (Fin 7)) = {6, 5, 4, 3, 2, 0, 1} := by
    ext x; fin_cases x <;> simp
  rw [e]; exact h

lemma chain_4 : Chain ({3, 2, 0, 1} : Set (Fin 7)) 0 1 :=
  ((Chain.base (i := (0 : Fin 7)) (j := 1) (by decide)).step 2 (by simp)).step 3 (by simp)

lemma chain_3 : Chain ({6, 4, 5} : Set (Fin 7)) 4 5 :=
  (Chain.base (i := (4 : Fin 7)) (j := 5) (by decide)).step 6 (by simp)

/-- Lifting data for the base group, in split coordinates. -/
structure Dat (B : Type) [Group B] [TopologicalSpace B] (c : B →* (Fin 3 → M7))
    (s : Fin 3 → Fin 7 → ℝ) : Prop where
  cont : Continuous c
  inj : Function.Injective c
  mem : ∀ b k, (c b k)ᵀ * diagonal (s k) * c b k = diagonal (s k)
  lp : ∀ (X : Type) [TopologicalSpace X] (A : Set X), IsPreconnected A → ∀ f : X → Fin 3 → M7,
    ContinuousOn f A → (∀ a ∈ A, ∀ k, (f a k)ᵀ * diagonal (s k) * f a k = diagonal (s k)) →
    (∃ a ∈ A, f a = 1) → ∃ f' : X → B, ContinuousOn f' A ∧ ∀ a ∈ A, c (f' a) = f a

variable {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SimplyConnectedSpace G]
  [Group B] [TopologicalSpace B] {p : G →* B}
  {c : B →* (Fin 3 → M7)} {s : Fin 3 → Fin 7 → ℝ}

lemma ker_disc (hp : IsCoveringMap p) : DiscreteTopology p.ker := by
  have h := (hp 1).discreteTopology_fiber
  exact h

lemma liftR (hp : IsCoveringMap p) (D : Dat B c s) (f : ℝ → Fin 3 → M7) (hf : Continuous f)
    (hW : ∀ t k, (f t k)ᵀ * diagonal (s k) * f t k = diagonal (s k)) (h0 : f 0 = 1) :
    ∃ R : ℝ → G, Continuous R ∧ R 0 = 1 ∧ ∀ t, c (p (R t)) = f t := by
  obtain ⟨f', h1, h2⟩ := D.lp ℝ Set.univ isPreconnected_univ f hf.continuousOn
    (fun t _ => hW t) ⟨0, Set.mem_univ _, h0⟩
  have h3 : f' 0 = 1 := D.inj (by rw [h2 0 (Set.mem_univ _), h0, map_one])
  obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨f', continuousOn_univ.1 h1⟩ 0 1 (by rw [map_one]; exact h3.symm)
  refine ⟨F, F.continuous, hF1, fun t => ?_⟩
  rw [show p (F t) = f' t from congrFun hF2 t, h2 t (Set.mem_univ _)]

lemma uG (hp : IsCoveringMap p) (D : Dat B c s) {f g : ℝ → G} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ t, c (p (f t)) = c (p (g t))) (h0 : f 0 = g 0) (t : ℝ) :
    f t = g t :=
  uniq p (ker_disc hp) isPreconnected_univ hf.continuousOn hg.continuousOn
    (fun a _ => D.inj (h a)) (Set.mem_univ 0) h0 t (Set.mem_univ t)

lemma central (hp : IsCoveringMap p) {z : G} (hz : z ∈ p.ker) (a : G) : a * z = z * a := by
  have h := uniq p (ker_disc hp) isPreconnected_univ (f := fun a => a * z * a⁻¹)
    (g := fun _ => z) (by fun_prop) (by fun_prop) (fun a _ => by
      rw [MonoidHom.mem_ker] at hz; simp [hz]) (Set.mem_univ 1) (by simp) a (Set.mem_univ a)
  exact mul_inv_eq_iff_eq_mul.1 h

lemma sq_one (hp : IsCoveringMap p) (D : Dat B c s) {f : ℝ → Fin 3 → M7} {R : ℝ → G}
    (r1 : Continuous R) (r2 : R 0 = 1) (r3 : ∀ t, c (p (R t)) = f t)
    (h1 : f (2 * Real.pi) = 1) (h2 : ∀ t, f t * f (-t) = 1) (w : G)
    (hw : ∀ t, c (p w) * f t = f (-t) * c (p w)) :
    R (2 * Real.pi) ∈ p.ker ∧ R (2 * Real.pi) * R (2 * Real.pi) = 1 := by
  have hz : R (2 * Real.pi) ∈ p.ker := by
    rw [MonoidHom.mem_ker]; apply D.inj; rw [r3, h1, map_one]
  refine ⟨hz, ?_⟩
  have e1 := uG hp D (f := fun t => w * R t) (g := fun t => R (-t) * w) (by fun_prop)
    (by fun_prop) (fun t => by simp only [map_mul, r3]; exact hw t) (by simp [r2]) (2 * Real.pi)
  have e2 := uG hp D (f := fun t => R t * R (-t)) (g := fun t => 1) (by fun_prop)
    (by fun_prop) (fun t => by simp only [map_mul, r3, map_one]; exact h2 t) (by simp [r2])
    (2 * Real.pi)
  rw [central hp hz w] at e1
  rw [← mul_right_cancel e1] at e2
  exact e2

lemma mW {k : Fin 3} {T : Set (Fin 7)} (hs : ∀ a ∈ T, ∀ b ∈ T, s k a = s k b) {g : M7}
    (hg : g ∈ SO T) (k' : Fin 3) : ((Pi.mulSingle k g : Fin 3 → M7) k')ᵀ * diagonal (s k') *
      (Pi.mulSingle k g : Fin 3 → M7) k' = diagonal (s k') := by
  by_cases h : k' = k
  · subst h; rw [Pi.mulSingle_eq_same]; exact diag_SO hs hg
  · rw [Pi.mulSingle_eq_of_ne h]; simp

lemma ms_cont (k : Fin 3) : Continuous fun g : M7 => (Pi.mulSingle k g : Fin 3 → M7) := by
  refine continuous_pi fun k' => ?_
  by_cases h : k' = k
  · subst h; simp only [Pi.mulSingle_eq_same]; exact continuous_id
  · simp only [Pi.mulSingle_eq_of_ne h]; exact continuous_const

lemma factor (hp : IsCoveringMap p) (D : Dat B c s) (k : Fin 3) (T : Set (Fin 7))
    (i j l : Fin 7) (hC : Chain T i j) (hl : l ∈ T) (hli : l ≠ i) (hlj : l ≠ j)
    (hs : ∀ a ∈ T, ∀ b ∈ T, s k a = s k b) :
    ∃ z ∈ p.ker, z * z = 1 ∧ ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      (q : G →* Q) (π : Q →* B), Continuous q → (∀ g, π (q g) = p g) → DiscreteTopology π.ker →
      q z = 1 → ∃ Φ : M7 → Q, ContinuousOn Φ (SO T) ∧
        (∀ g ∈ SO T, c (π (Φ g)) = Pi.mulSingle k g) ∧ Φ 1 = 1 := by
  obtain ⟨hi, hj, hij, hc, hT, H⟩ := hC
  have hms : Continuous fun g : M7 => (Pi.mulSingle k g : Fin 3 → M7) := ms_cont k
  have hR : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ R : ℝ → G, Continuous R ∧ R 0 = 1 ∧
      ∀ t, c (p (R t)) = Pi.mulSingle k (rot a b t) := fun a ha b hb hab =>
    liftR hp D (fun t => Pi.mulSingle k (rot a b t)) (hms.comp (rot_cont a b))
      (fun t => mW hs (SO.rot hab ha hb t)) (by simp only [rot_zero, Pi.mulSingle_one])
  obtain ⟨R, r1, r2, r3⟩ := hR i hi j hj hij
  obtain ⟨Rw, w1, w2, w3⟩ := hR j hj l hl hlj.symm
  obtain ⟨z1, z2⟩ := sq_one hp D r1 r2 r3 (by simp only [rot_two_pi, Pi.mulSingle_one])
    (fun t => by
      rw [← Pi.mulSingle_mul, rot_add hij, add_neg_cancel, rot_zero, Pi.mulSingle_one])
    (Rw Real.pi) (fun t => by
      rw [w3, ← Pi.mulSingle_mul, ← Pi.mulSingle_mul, rot_conj hij hli hlj])
  refine ⟨_, z1, z2, ?_⟩
  intro Q _ _ _ q π hq hπ hD hqz
  obtain ⟨φ, f1, f2⟩ := D.lp M7 (SO T) hc (fun g => Pi.mulSingle k g) hms.continuousOn
    (fun g hg => mW hs hg) ⟨1, SO.one T, Pi.mulSingle_one k⟩
  have hφR : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ t, c (φ (rot a b t)) = Pi.mulSingle k (rot a b t) :=
    fun a ha b hb hab t => f2 _ (SO.rot hab ha hb t)
  obtain ⟨Φ, g1, g2, g3⟩ := H Q B π φ hD
    (fun g hg h hh => D.inj (by
      rw [map_mul, f2 _ hg, f2 _ hh, f2 _ (hg.mul hh), Pi.mulSingle_mul]))
    (fun a ha b hb hab => by
      obtain ⟨S, s1, s2, s3⟩ := hR a ha b hb hab
      exact ⟨fun t => q (S t), hq.comp s1, by simp only [s2, map_one], fun t => D.inj (by
        rw [hπ, s3, hφR a ha b hb hab])⟩)
    (fun S s1 s2 s3 => by
      have := uniq π hD isPreconnected_univ (f := S) (g := fun t => q (R t)) s1.continuousOn
        (hq.comp r1).continuousOn (fun t _ => D.inj (by
          rw [s3, hπ, r3, hφR i hi j hj hij])) (Set.mem_univ 0) (by simp only [s2, r2, map_one])
        (2 * Real.pi) (Set.mem_univ _)
      rw [this]; exact hqz)
  exact ⟨Φ, g1, fun g hg => by rw [g2 g hg, f2 g hg], g3⟩

lemma detconn {X n : Type} [TopologicalSpace X] [Fintype n] [DecidableEq n] {A : Set X}
    (hA : IsPreconnected A) (f : X → Matrix n n ℝ) (hf : ContinuousOn f A)
    (h1 : ∀ a ∈ A, (f a)ᵀ * f a = 1) {a0 : X} (h0 : a0 ∈ A) (h2 : f a0 = 1) :
    ∀ a ∈ A, (f a).det = 1 := by
  have hd : ∀ a ∈ A, ((f a).det - 1) * ((f a).det + 1) = 0 := fun a ha => by
    have := congrArg Matrix.det (h1 a ha)
    rw [det_mul, det_transpose, det_one] at this
    linear_combination this
  intro a ha
  rcases mul_eq_zero.1 (hd a ha) with h | h
  · linarith
  exfalso
  have hdc : ContinuousOn (fun a => (f a).det) A := (continuous_id.matrix_det).comp_continuousOn hf
  have := hA.intermediate_value ha h0 hdc
  have h3 : (0 : ℝ) ∈ (fun a => (f a).det) '' A := this ⟨by
    change (f a).det ≤ 0; linarith, by
    change 0 ≤ (f a0).det; rw [h2, det_one]; norm_num⟩
  obtain ⟨b, hb, e⟩ := h3
  have := hd b hb
  simp only at e
  rw [e] at this
  norm_num at this

lemma swp (t : ℝ) : (rot 0 2 (Real.pi / 2) * rot 1 3 (Real.pi / 2) * rot 0 1 t : M7) =
    rot 2 3 t * (rot 0 2 (Real.pi / 2) * rot 1 3 (Real.pi / 2)) := by
  rw [← Matrix.mul_assoc]
  ext a b
  simp only [mul_rot]
  fin_cases a <;> fin_cases b <;> simp [rot]

def v3 : Fin 3 → Fin 7 := ![4, 5, 6]

lemma sub_orth {g : M7} (hg : g ∈ SO ({6, 4, 5} : Set (Fin 7))) :
    (g.submatrix v3 v3)ᵀ * g.submatrix v3 v3 = 1 := by
  have hz : ∀ l, l ∉ ({6, 4, 5} : Set (Fin 7)) → ∀ b, g l b = (1 : M7) b l := fun l hl b => by
    rw [← hg.tr.2.2 l hl b, transpose_apply]
  have h0 := hz 0 (by simp)
  have h1 := hz 1 (by simp)
  have h2 := hz 2 (by simp)
  have h3 := hz 3 (by simp)
  ext a b
  have h := congrFun (congrFun hg.1 (v3 a)) (v3 b)
  rw [Matrix.mul_apply, Fin.sum_univ_seven] at h
  have z0 : ∀ a, (1 : M7) (v3 a) 0 = 0 := fun a => Matrix.one_apply_ne (by revert a; decide)
  have z1 : ∀ a, (1 : M7) (v3 a) 1 = 0 := fun a => Matrix.one_apply_ne (by revert a; decide)
  have z2 : ∀ a, (1 : M7) (v3 a) 2 = 0 := fun a => Matrix.one_apply_ne (by revert a; decide)
  have z3 : ∀ a, (1 : M7) (v3 a) 3 = 0 := fun a => Matrix.one_apply_ne (by revert a; decide)
  simp only [transpose_apply, h0, h1, h2, h3, z0, z1, z2, z3, mul_zero, zero_add] at h
  have e : (1 : M7) (v3 a) (v3 b) = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b :=
    congrFun (congrFun (Matrix.submatrix_one (α := ℝ) v3 (by decide)) a) b
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  exact h.trans e

lemma sub_SO {g : M7} (hg : g ∈ SO ({6, 4, 5} : Set (Fin 7))) :
    g.submatrix v3 v3 ∈ SO (Set.univ : Set (Fin 3)) := by
  refine ⟨sub_orth hg, ?_, fun j hj => absurd (Set.mem_univ j) hj⟩
  refine detconn chain_3.2.2.2.1 (fun g : M7 => g.submatrix v3 v3) (by fun_prop)
    (fun a ha => sub_orth ha) (SO.one _) ?_ g hg
  exact Matrix.submatrix_one v3 (by decide)

noncomputable def e4 : Fin 7 → ℝ := fun i => if i < 4 then 1 else 0

lemma sub_rot (t : ℝ) : (blk (1 - e4) (rot 0 1 t * rot 4 5 t)).submatrix v3 v3 = rot 0 1 t := by
  ext a b
  rw [submatrix_apply, blk, Matrix.add_apply, diagonal_mul, mul_rot]
  fin_cases a <;> fin_cases b <;> simp [v3, e4, rot]

lemma quot_disc {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group B]
    (p : G →* B) (hD : DiscreteTopology p.ker) (N : Subgroup G) [N.Normal]
    (hN : ∀ x ∈ N, p x = 1) : DiscreteTopology (QuotientGroup.lift N p hN).ker := by
  have h1 : IsOpen ({1} : Set p.ker) := isOpen_discrete _
  obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1 h1
  have h2 : (1 : G) ∈ U := by
    have : (1 : p.ker) ∈ (Subtype.val ⁻¹' U : Set p.ker) := by rw [hU']; rfl
    exact this
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_induced_iff]
  refine ⟨((↑) : G → G ⧸ N) '' U, QuotientGroup.isOpenMap_coe U hU, ?_⟩
  ext x
  constructor
  · rintro ⟨u, hu, e⟩
    have h3 : p u = 1 := by
      have := MonoidHom.mem_ker.1 x.2
      rw [← e] at this
      exact this
    have h4 : (⟨u, h3⟩ : p.ker) ∈ (Subtype.val ⁻¹' U : Set p.ker) := hu
    rw [hU'] at h4
    have h5 : u = 1 := congrArg Subtype.val h4
    refine Subtype.ext ?_
    rw [← e, h5]; rfl
  · rintro rfl
    exact ⟨1, h2, rfl⟩

theorem core {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] {p : G →* B}
    (hs : Function.Surjective p) (hp : IsCoveringMap p)
    {c : B →* (Fin 3 → M7)} {s : Fin 3 → Fin 7 → ℝ} (D : Dat B c s) (hs0 : ∀ i, s 0 i = 1)
    (hs1 : ∀ k, k ≠ 0 → ∀ i, s k i = if i < 4 then 1 else -1) :
    Finite p.ker ∧ (∀ z ∈ p.ker, z ^ 2 = 1) ∧ ∃ x y : G,
      (∀ k, c (p x) k = rot 0 1 Real.pi * rot 2 3 Real.pi) ∧
      (∀ k, c (p y) k = rot 0 1 Real.pi * rot 4 5 Real.pi) ∧ x ^ 2 = 1 ∧ y ^ 2 ≠ 1 := by
  classical
  have hpc := hp.continuous
  have hD := ker_disc hp
  have sc : ∀ k i j, ((i < 4) ↔ (j < 4)) → s k i = s k j := fun k i j h => by
    by_cases hk : k = 0
    · subst hk; rw [hs0, hs0]
    · rw [hs1 k hk, hs1 k hk]; simp only [h]
  have spm : ∀ k i, s k i = 1 ∨ s k i = -1 := fun k i => by
    by_cases hk : k = 0
    · subst hk; left; exact hs0 i
    · rw [hs1 k hk]; split_ifs <;> simp
  have hBu : IsPreconnected (Set.univ : Set B) := by
    rw [← hs.range_eq]; exact isPreconnected_range hpc
  -- the deformation to the maximal compact subgroup
  choose F hF1 hF2 using fun k => deform (s k) (spm k)
  have hck : ∀ k, Continuous fun b => c b k := fun k => (continuous_apply k).comp D.cont
  obtain ⟨f', f1, f2⟩ := D.lp (B × ℝ) (Set.univ ×ˢ Set.Icc 0 1) (hBu.prod isPreconnected_Icc)
    (fun x k => F k (c x.1 k) x.2)
    (continuousOn_pi.2 fun k => (hF1 k).comp (f := fun x : B × ℝ => (c x.1 k, x.2))
      (((hck k).comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun x hx => ⟨D.mem x.1 k, hx.2⟩))
    (fun x hx k => (hF2 k _ (D.mem x.1 k)).1 x.2 hx.2)
    ⟨(1, 1), ⟨Set.mem_univ _, by simp⟩, by
      funext k; simp only; rw [(hF2 k _ (D.mem 1 k)).2.1]; simp⟩
  have f3 : ∀ b, f' (b, 1) = b := fun b => D.inj (by
    rw [f2 _ ⟨Set.mem_univ _, by simp⟩]
    funext k; exact (hF2 k _ (D.mem b k)).2.1)
  let κ : B → B := fun b => f' (b, 0)
  have κc : Continuous κ := f1.comp_continuous (by fun_prop) (fun b => ⟨Set.mem_univ _, by simp⟩)
  have κe : ∀ b k, c (κ b) k = F k (c b k) 0 := fun b k => by
    simp only [κ]; rw [f2 _ ⟨Set.mem_univ _, by simp⟩]
  let H : C(unitInterval × B, B) := ⟨fun x => f' (x.2, x.1) * (κ x.2)⁻¹,
    (f1.comp_continuous (by fun_prop) (fun x => ⟨Set.mem_univ _, x.1.2⟩)).mul
      (κc.comp continuous_snd).inv⟩
  have H0 : ∀ b, H (0, b) = p ((ContinuousMap.const B (1 : G)) b) := fun b => by
    change f' (b, ((0 : unitInterval) : ℝ)) * (κ b)⁻¹ = p 1
    rw [map_one]; exact mul_inv_cancel (κ b)
  let lam : B → G := fun b => hp.liftHomotopy H (ContinuousMap.const B 1) H0 (1, b)
  have lamc : Continuous lam := by
    exact (hp.liftHomotopy H (ContinuousMap.const B 1) H0).continuous.comp (by fun_prop)
  have lamp : ∀ b, p (lam b) = b * (κ b)⁻¹ := fun b => by
    have := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const B 1) H0) (1, b)
    refine this.trans ?_
    change f' (b, ((1 : unitInterval) : ℝ)) * (κ b)⁻¹ = _
    rw [Set.Icc.coe_one, f3]
  -- the compact blocks
  have mJ : ∀ b k, c (κ b) k * diagonal (s k) = diagonal (s k) * c (κ b) k := fun b k => by
    rw [κe]; exact (hF2 k _ (D.mem b k)).2.2.1
  have JJ : ∀ k, (diagonal (s k) : M7) * diagonal (s k) = 1 := fun k => by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rcases spm k i with h | h <;> rw [h] <;> norm_num
  have mO : ∀ b k, (c (κ b) k)ᵀ * c (κ b) k = 1 := fun b k => by
    have h := D.mem (κ b) k
    rw [Matrix.mul_assoc, ← mJ, ← Matrix.mul_assoc] at h
    have := congrArg (fun x => x * diagonal (s k)) h
    simpa only [Matrix.mul_assoc, JJ, Matrix.mul_one] using this
  have he4 : ∀ i, e4 i * e4 i = e4 i := fun i => by unfold e4; split_ifs <;> simp
  have he3 : ∀ i, (1 - e4) i * (1 - e4) i = (1 - e4) i := fun i => by
    simp only [Pi.sub_apply, Pi.one_apply]; unfold e4; split_ifs <;> simp
  have m4 : ∀ b k, k ≠ 0 → c (κ b) k * diagonal e4 = diagonal e4 * c (κ b) k := fun b k hk => by
    have : (diagonal e4 : M7) = (1 / 2 : ℝ) • (1 + diagonal (s k)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [hs1 k hk, e4]; split_ifs <;> norm_num
      · simp [h]
    rw [this, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mJ, Matrix.mul_one, Matrix.one_mul]
  have m3 : ∀ b k, k ≠ 0 → c (κ b) k * diagonal (1 - e4) = diagonal (1 - e4) * c (κ b) k :=
    fun b k hk => by
      have : (diagonal (1 - e4) : M7) = 1 - diagonal e4 := by
        ext i j; by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [this, mul_sub, sub_mul, m4 b k hk, Matrix.mul_one, Matrix.one_mul]
  have κ1 : c (κ 1) = 1 := by
    funext k
    rw [κe, map_one, Pi.one_apply]
    exact (hF2 k 1 (by simp)).2.2.2 (by simp) 0
  have bc : ∀ e k, Continuous fun b => blk e (c (κ b) k) := fun e k => by
    unfold blk; exact (continuous_const.mul ((hck k).comp κc)).add continuous_const
  have bS : ∀ (e : Fin 7 → ℝ) (k : Fin 3) (T : Set (Fin 7)), (∀ i, e i * e i = e i) →
      (∀ b, c (κ b) k * diagonal e = diagonal e * c (κ b) k) → (∀ j, j ∉ T → e j = 0) →
      ∀ b, blk e (c (κ b) k) ∈ SO T := fun e k T he hc hT b =>
    ⟨blk_orth he (mO b k) (hc b), detconn hBu (fun b => blk e (c (κ b) k)) (bc e k).continuousOn
      (fun b _ => blk_orth he (mO b k) (hc b)) (Set.mem_univ 1)
      (by simp only [κ1, Pi.one_apply]; exact blk_one e) b (Set.mem_univ b),
      fun j hj i => blk_col (hc b) (hT j hj) i⟩
  have T0 : ∀ b, blk 1 (c (κ b) 0) ∈ SO (Set.univ : Set (Fin 7)) :=
    bS 1 0 _ (by simp) (fun b => by simp) (by simp)
  have hT4 : ∀ j : Fin 7, j ∉ ({3, 2, 0, 1} : Set (Fin 7)) → e4 j = 0 := by
    intro j hj; fin_cases j <;> simp [e4] at hj ⊢
  have hT3 : ∀ j : Fin 7, j ∉ ({6, 4, 5} : Set (Fin 7)) → (1 - e4) j = 0 := by
    intro j hj; fin_cases j <;> simp [e4] at hj ⊢
  have T4 : ∀ k, k ≠ 0 → ∀ b, blk e4 (c (κ b) k) ∈ SO ({3, 2, 0, 1} : Set (Fin 7)) :=
    fun k hk => bS e4 k _ he4 (fun b => m4 b k hk) hT4
  have T3 : ∀ k, k ≠ 0 → ∀ b, blk (1 - e4) (c (κ b) k) ∈ SO ({6, 4, 5} : Set (Fin 7)) :=
    fun k hk => bS _ k _ he3 (fun b => m3 b k hk) hT3
  -- the generators of the kernel
  have c4 : ∀ k, ∀ a ∈ ({3, 2, 0, 1} : Set (Fin 7)), ∀ b ∈ ({3, 2, 0, 1} : Set (Fin 7)),
      s k a = s k b := fun k a ha b hb => sc k a b (by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide)
  have c3 : ∀ k, ∀ a ∈ ({6, 4, 5} : Set (Fin 7)), ∀ b ∈ ({6, 4, 5} : Set (Fin 7)),
      s k a = s k b := fun k a ha b hb => sc k a b (by
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide)
  obtain ⟨z0, a0, b0, L0⟩ := factor hp D 0 Set.univ 0 1 2 chain_all (by simp) (by decide)
    (by decide) (fun a _ b _ => by rw [hs0, hs0])
  obtain ⟨z1, a1, b1, L1⟩ := factor hp D 1 _ 0 1 2 chain_4 (by simp) (by decide) (by decide) (c4 1)
  obtain ⟨z2, a2, b2, L2⟩ := factor hp D 1 _ 4 5 6 chain_3 (by simp) (by decide) (by decide) (c3 1)
  obtain ⟨z3, a3, b3, L3⟩ := factor hp D 2 _ 0 1 2 chain_4 (by simp) (by decide) (by decide) (c4 2)
  obtain ⟨z4, a4, b4, L4⟩ := factor hp D 2 _ 4 5 6 chain_3 (by simp) (by decide) (by decide) (c3 2)
  let K : Set G := {z0, z1, z2, z3, z4}
  have hK : ∀ z ∈ K, z ∈ p.ker ∧ z * z = 1 := by
    rintro z (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩]
  let N : Subgroup G := Subgroup.closure K
  have hN : ∀ x ∈ N, x ∈ p.ker ∧ x * x = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hK x hx
    | one => exact ⟨one_mem _, one_mul 1⟩
    | mul x y _ _ hx hy =>
      refine ⟨mul_mem hx.1 hy.1, ?_⟩
      calc x * y * (x * y) = x * (y * x) * y := by group
        _ = (x * x) * (y * y) := by rw [central hp hx.1 y]; group
        _ = 1 := by rw [hx.2, hy.2, one_mul]
    | inv x _ hx => exact ⟨inv_mem hx.1, (mul_inv_rev x x).symm.trans (by rw [hx.2, inv_one])⟩
  have hNn : N.Normal := ⟨fun n hn g => by
    rw [central hp (hN n hn).1 g, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
  have hNp : ∀ x ∈ N, p x = 1 := fun x hx => MonoidHom.mem_ker.1 (hN x hx).1
  let π : G ⧸ N →* B := QuotientGroup.lift N p hNp
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hπD : DiscreteTopology π.ker := quot_disc p hD N hNp
  have qc : Continuous q := QuotientGroup.continuous_mk
  have πq : ∀ g, π (q g) = p g := fun g => rfl
  have πc : Continuous π := (QuotientGroup.isQuotientMap_mk (N := N)).continuous_iff.2 hpc
  have qz : ∀ z ∈ K, q z = 1 := fun z hz =>
    (QuotientGroup.eq_one_iff z).2 (Subgroup.subset_closure hz)
  obtain ⟨Φ0, u0, y0, -⟩ := L0 _ q π qc πq hπD (qz _ (by simp [K]))
  obtain ⟨Φ1, u1, y1, -⟩ := L1 _ q π qc πq hπD (qz _ (by simp [K]))
  obtain ⟨Φ2, u2, y2, -⟩ := L2 _ q π qc πq hπD (qz _ (by simp [K]))
  obtain ⟨Φ3, u3, y3, -⟩ := L3 _ q π qc πq hπD (qz _ (by simp [K]))
  obtain ⟨Φ4, u4, y4, -⟩ := L4 _ q π qc πq hπD (qz _ (by simp [K]))
  let τ : B → G ⧸ N := fun b => Φ0 (blk 1 (c (κ b) 0)) *
    ((Φ1 (blk e4 (c (κ b) 1)) * Φ2 (blk (1 - e4) (c (κ b) 1))) *
    (Φ3 (blk e4 (c (κ b) 2)) * Φ4 (blk (1 - e4) (c (κ b) 2))))
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have τc : Continuous τ :=
    (u0.comp_continuous (bc _ _) T0).mul (((u1.comp_continuous (bc _ _) (T4 1 h10)).mul
      (u2.comp_continuous (bc _ _) (T3 1 h10))).mul ((u3.comp_continuous (bc _ _) (T4 2 h20)).mul
      (u4.comp_continuous (bc _ _) (T3 2 h20))))
  have τπ : ∀ b, π (τ b) = κ b := fun b => D.inj (by
    simp only [τ, map_mul]
    rw [y0 _ (T0 b), y1 _ (T4 1 h10 b), y2 _ (T3 1 h10 b), y3 _ (T4 2 h20 b), y4 _ (T3 2 h20 b),
      ← Pi.mulSingle_mul, ← Pi.mulSingle_mul, blk_mul he4 (m4 b 1 h10), blk_mul he4 (m4 b 2 h20)]
    have : blk 1 (c (κ b) 0) = c (κ b) 0 := by simp [blk]
    rw [this]
    funext k
    fin_cases k <;> simp [Pi.mulSingle, Function.update])
  let σ : B → G ⧸ N := fun b => q (lam b) * τ b
  have σc : Continuous σ := (qc.comp lamc).mul τc
  have σπ : ∀ b, π (σ b) = b := fun b => by
    simp only [σ, map_mul]; rw [πq, lamp, τπ, inv_mul_cancel_right]
  have hQu : IsPreconnected (Set.univ : Set (G ⧸ N)) := by
    rw [← (QuotientGroup.mk'_surjective N).range_eq]; exact isPreconnected_range qc
  have key := uniq π hπD hQu (f := fun x => σ (π x)) (g := fun x => x * σ 1)
    (σc.comp πc).continuousOn (by fun_prop) (fun x _ => by
      have h1 := σπ (π x)
      have h2 := σπ 1
      change π (σ (π x)) = π (x * σ 1)
      rw [h1, map_mul π x, h2, mul_one])
    (Set.mem_univ 1) (by simp only [map_one, one_mul])
  have hker : ∀ x ∈ p.ker, x ∈ N := fun x hx => by
    have h := key (q x) (Set.mem_univ _)
    simp only [πq, MonoidHom.mem_ker.1 hx] at h
    exact (QuotientGroup.eq_one_iff x).1 (right_eq_mul.1 h)
  have hKf : K.Finite := by simp [K]
  have hfin : Finite p.ker := by
    have := hKf.to_subtype
    letI : CommGroup N := Subgroup.closureCommGroupOfComm
      (fun x hx y _ => (central hp (hK x hx).1 y).symm)
    have hfg : Group.FG N := Group.closure_finite_fg K
    have : Finite N := CommGroup.finite_of_fg_isMulTorsion N (by
      intro x
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, Subtype.ext (by
        have := (hN x.1 x.2).2
        rw [← pow_two] at this; exact this)⟩)
    exact Finite.of_injective (fun x : p.ker => (⟨x.1, hker x.1 x.2⟩ : N)) (fun x y h =>
      Subtype.ext (congrArg (fun z : N => z.1) h))
  refine ⟨hfin, fun z hz => by rw [pow_two]; exact (hN z (hker z hz)).2, ?_⟩
  -- the two elements
  have rW : ∀ i j : Fin 7, i ≠ j → ((i < 4) ↔ (j < 4)) → ∃ R : ℝ → G, Continuous R ∧ R 0 = 1 ∧
      ∀ t, c (p (R t)) = fun _ => rot i j t := fun i j hij h => by
    refine liftR hp D (fun t _ => rot i j t) (continuous_pi fun _ => rot_cont i j) (fun t k => ?_)
      (by funext k; simp only [rot_zero, Pi.one_apply])
    refine diag_SO (T := {i, j}) ?_ (SO.rot hij (by simp) (by simp) t)
    rintro a (rfl | rfl) b (rfl | rfl)
    exacts [rfl, sc k _ _ h, sc k _ _ h.symm, rfl]
  obtain ⟨A, A1, A2, A3⟩ := rW 0 1 (by decide) (by decide)
  obtain ⟨C, C1, C2, C3⟩ := rW 2 3 (by decide) (by decide)
  obtain ⟨E, E1, E2, E3⟩ := rW 4 5 (by decide) (by decide)
  obtain ⟨U, U1, U2, U3⟩ := rW 0 2 (by decide) (by decide)
  obtain ⟨V, V1, V2, V3⟩ := rW 1 3 (by decide) (by decide)
  obtain ⟨W, W1, W2, W3⟩ := rW 1 2 (by decide) (by decide)
  obtain ⟨zA, zA2⟩ := sq_one hp D A1 A2 A3 (by funext k; simp only [rot_two_pi, Pi.one_apply])
    (fun t => by
      funext k
      simp only [Pi.mul_apply, Pi.one_apply]
      rw [rot_add (by decide), add_neg_cancel, rot_zero]) (W Real.pi)
    (fun t => by
      rw [W3]; funext k
      exact rot_conj (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) t)
  have dbl : ∀ (S : ℝ → G), Continuous S → S 0 = 1 → ∀ i j : Fin 7, i ≠ j → i ≠ 0 → i ≠ 1 →
      j ≠ 0 → j ≠ 1 → (∀ t, c (p (S t)) = fun _ => rot i j t) →
      (A Real.pi * S Real.pi) ^ 2 = A (2 * Real.pi) * S (2 * Real.pi) := by
    intro S S1 S2 i j hij h1 h2 h3 h4 S3
    rw [pow_two]
    refine uG hp D (f := fun t => A t * S t * (A t * S t)) (g := fun t => A (2 * t) * S (2 * t))
      (by fun_prop) (by fun_prop) (fun t => ?_) (by simp [A2, S2]) Real.pi
    simp only [map_mul, A3, S3]
    funext k
    simp only [Pi.mul_apply]
    have hcm : (rot i j t : M7) * rot 0 1 t = rot 0 1 t * rot i j t :=
      rot_comm (S := {i, j}) (by decide) (SO.rot hij (by simp) (by simp) t)
        (by simp [h1.symm, h3.symm]) (by simp [h2.symm, h4.symm]) t
    rw [two_mul, ← rot_add (by decide), ← rot_add hij]
    calc rot 0 1 t * rot i j t * (rot 0 1 t * rot i j t)
        = rot 0 1 t * (rot i j t * rot 0 1 t) * rot i j t := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcm]; simp only [Matrix.mul_assoc]
  refine ⟨A Real.pi * C Real.pi, A Real.pi * E Real.pi, fun k => ?_, fun k => ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, A3, C3]; rfl
  · rw [map_mul, map_mul, A3, E3]; rfl
  · rw [dbl C C1 C2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) C3]
    have h := uG hp D (f := fun t => U (Real.pi / 2) * V (Real.pi / 2) * A t)
      (g := fun t => C t * (U (Real.pi / 2) * V (Real.pi / 2))) (by fun_prop) (by fun_prop)
      (fun t => by
        simp only [map_mul, A3, C3, U3, V3]
        funext k
        exact swp t) (by simp [A2, C2]) (2 * Real.pi)
    rw [central hp zA] at h
    rw [← mul_right_cancel h]; exact zA2
  · rw [dbl E E1 E2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) E3]
    intro h
    refine no_loop (fun g => (blk (1 - e4) (c (κ (p g)) 1)).submatrix v3 v3)
      (((bc _ _).comp hpc).matrix_submatrix v3 v3) (fun g => sub_SO (T3 1 h10 (p g)))
      (fun t => A t * E t) (by fun_prop) (fun t => ?_) (by simp only [A2, E2, one_mul]; exact h.symm)
    have h1 : c (p (A t * E t)) 1 = rot 0 1 t * rot 4 5 t := by
      rw [map_mul, map_mul, A3, E3]; rfl
    have h2 : c (κ (p (A t * E t))) 1 = rot 0 1 t * rot 4 5 t := by
      have h3 := D.mem (p (A t * E t)) 1
      rw [κe, h1]
      rw [h1] at h3
      refine (hF2 1 _ h3).2.2.2 ?_ 0
      have hO : ((rot 0 1 t * rot 4 5 t : M7))ᵀ * (rot 0 1 t * rot 4 5 t) = 1 :=
        ((SO.rot (S := Set.univ) (i := (0 : Fin 7)) (j := 1) (by decide) (by simp) (by simp) t).mul
          (SO.rot (i := (4 : Fin 7)) (j := 5) (by decide) (by simp) (by simp) t)).1
      have hO' := mul_eq_one_comm.1 hO
      have := congrArg (fun x => (rot 0 1 t * rot 4 5 t : M7) * x) h3
      simp only [← Matrix.mul_assoc] at this hO'
      rw [hO', Matrix.one_mul] at this
      rw [← Matrix.mul_assoc]
      exact this.symm
    rw [h2]; exact sub_rot t

def MM : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, -1]
def TT : Matrix (Fin 3 × Fin 7) (Fin 3 × Fin 7) ℝ := Matrix.blockDiagonal (fun _ : Fin 7 => MM)
def JM : Matrix (Fin 3 × Fin 7) (Fin 3 × Fin 7) ℝ :=
  Matrix.blockDiagonal (fun i : Fin 7 => if i < 4 then 1 else MM)

lemma roots : ∃ r : Fin 3 → ℝ, 0 < r 0 ∧ r 1 < 0 ∧ r 2 < 0 ∧ Function.Injective r ∧
    ∀ k, r k ^ 3 + r k ^ 2 - 2 * r k - 1 = 0 := by
  have hf : Continuous fun x : ℝ => x ^ 3 + x ^ 2 - 2 * x - 1 := by fun_prop
  obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf.continuousOn
    (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hf.continuousOn
    (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  obtain ⟨d, hd, hd'⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1) hf.continuousOn
    (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  simp only at ha' hb' hd'
  have b0 : b ≠ 0 := by rintro rfl; norm_num at hb'
  have b1 : b ≠ -1 := by rintro rfl; norm_num at hb'
  have b2 : b < 0 := lt_of_le_of_ne hb.2 b0
  have b3 : -1 < b := lt_of_le_of_ne hb.1 (Ne.symm b1)
  have a1 := ha.1
  have d1 := hd.2
  refine ⟨![a, b, d], by simp; linarith, by simpa using b2, by simp; linarith, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith
  · intro k; fin_cases k <;> simp <;> assumption

def vv (r : ℝ) : Fin 3 → ℝ := ![1, r, r ^ 2 - 1]

lemma MM_vv {r : ℝ} (h : r ^ 3 + r ^ 2 - 2 * r - 1 = 0) (a : Fin 3) :
    ∑ b, MM a b * vv r b = r * vv r a := by
  rw [Fin.sum_univ_three]
  fin_cases a <;> simp [MM, vv] <;>
    first | ring1 | linear_combination -h | linear_combination h

lemma vv_orth {r t : ℝ} (h : r ^ 3 + r ^ 2 - 2 * r - 1 = 0) (h' : t ^ 3 + t ^ 2 - 2 * t - 1 = 0)
    (hne : r ≠ t) : ∑ a, vv r a * vv t a = 0 := by
  have h1 : (r - t) * ∑ a, vv r a * vv t a = 0 := by
    have e : ∑ a, vv r a * vv t a = 1 + r * t + (r ^ 2 - 1) * (t ^ 2 - 1) := by
      rw [Fin.sum_univ_three]; simp [vv]
    rw [e]
    linear_combination (t ^ 2 - 1) * h - (r ^ 2 - 1) * h'
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne)

lemma exS : ∃ (S : Matrix (Fin 3 × Fin 7) (Fin 3 × Fin 7) ℝ) (r : Fin 3 → ℝ)
    (s : Fin 3 → Fin 7 → ℝ), (∀ i, s 0 i = 1) ∧
    (∀ k, k ≠ 0 → ∀ i, s k i = if i < 4 then 1 else -1) ∧ Function.Injective r ∧
    TT * S = S * diagonal (fun x => r x.1) ∧ Sᵀ * JM * S = diagonal (fun x => s x.1 x.2) ∧
    ∀ x y, x.2 ≠ y.2 → S x y = 0 := by
  obtain ⟨r, r0, r1, r2, hinj, hr⟩ := roots
  have hrne : ∀ k, r k ≠ 0 := fun k h => by have := hr k; rw [h] at this; norm_num at this
  let n : Fin 3 → ℝ := fun k => ∑ a, vv (r k) a * vv (r k) a
  have hn : ∀ k, 0 < n k := fun k => by
    have e : n k = 1 + r k ^ 2 + (r k ^ 2 - 1) ^ 2 := by
      simp only [n, Fin.sum_univ_three]; simp [vv]; ring
    rw [e]; positivity
  let w : Fin 3 → Fin 7 → ℝ := fun k i => (√(n k * if i < 4 then 1 else |r k|))⁻¹
  have hw : ∀ k i, w k i * w k i = (n k * if i < 4 then 1 else |r k|)⁻¹ := fun k i => by
    have : 0 ≤ n k * if i < 4 then 1 else |r k| := by
      have := (hn k).le
      split_ifs <;> positivity
    simp only [w]; rw [← mul_inv, Real.mul_self_sqrt this]
  let S : Matrix (Fin 3 × Fin 7) (Fin 3 × Fin 7) ℝ :=
    Matrix.of fun x y => if x.2 = y.2 then w y.1 y.2 * vv (r y.1) x.1 else 0
  have hZ : ∀ (z : Fin 7 → Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 × Fin 7),
      (Matrix.blockDiagonal z * S) x y =
        if x.2 = y.2 then w y.1 y.2 * ∑ b, z x.2 x.1 b * vv (r y.1) b else 0 := by
    intro z x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.blockDiagonal_apply, S, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs with h
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    · simp
  refine ⟨S, r, fun k i => if i < 4 then 1 else SignType.sign (r k), ?_, ?_, hinj, ?_, ?_, ?_⟩
  · intro i; simp [sign_pos r0]
  · intro k hk i
    have : r k < 0 := by
      fin_cases k
      · exact absurd rfl hk
      · exact r1
      · exact r2
    simp [sign_neg this]
  · ext x y
    rw [TT, hZ, mul_diagonal]
    simp only [S, Matrix.of_apply, MM_vv (hr y.1)]
    split_ifs <;> ring
  · ext x y
    rw [Matrix.mul_assoc, JM, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hZ, transpose_apply, S, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hs : ∀ a, ∑ b, (if x.2 < 4 then (1 : Matrix (Fin 3) (Fin 3) ℝ) else MM) a b *
        vv (r y.1) b = (if x.2 < 4 then 1 else r y.1) * vv (r y.1) a := fun a => by
      split_ifs
      · simp [Matrix.one_apply]
      · exact MM_vv (hr y.1) a
    simp only [hs]
    rw [Matrix.diagonal_apply]
    by_cases h2 : x.2 = y.2
    · by_cases h1 : x.1 = y.1
      · have hxy : x = y := Prod.ext h1 h2
        subst hxy
        simp only [if_true]
        have e : ∑ a, w x.1 x.2 * vv (r x.1) a * (w x.1 x.2 *
            ((if x.2 < 4 then 1 else r x.1) * vv (r x.1) a)) =
            (w x.1 x.2 * w x.1 x.2) * (if x.2 < 4 then 1 else r x.1) * n x.1 := by
          simp only [n]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        rw [e, hw]
        have h3 := (hn x.1).ne'
        have h4 := hrne x.1
        split_ifs
        · field_simp
        · rcases lt_or_gt_of_ne h4 with h | h
          · rw [sign_neg h, abs_of_neg h]; simp; field_simp
          · rw [sign_pos h, abs_of_pos h]; simp; field_simp
      · rw [if_neg (fun h => h1 (congrArg Prod.fst h))]
        simp only [h2, if_true]
        have e : ∑ a, w x.1 y.2 * vv (r x.1) a * (w y.1 y.2 *
            ((if y.2 < 4 then 1 else r y.1) * vv (r y.1) a)) =
            (w x.1 y.2 * w y.1 y.2) * (if y.2 < 4 then 1 else r y.1) *
              ∑ a, vv (r x.1) a * vv (r y.1) a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        rw [e, vv_orth (hr _) (hr _) (fun h => h1 (hinj h)), mul_zero]
    · rw [if_neg (fun h => h2 (congrArg Prod.snd h))]
      simp [h2]
  · intro x y h; simp [S, h]

abbrev M21 := Matrix (Fin 3 × Fin 7) (Fin 3 × Fin 7) ℝ

def DD (h : Fin 3 → M7) : M21 := (Matrix.blockDiagonal h).submatrix Prod.swap Prod.swap

lemma DD_mul (h h' : Fin 3 → M7) : DD (h * h') = DD h * DD h' := by
  have : (h * h') = fun k => h k * h' k := rfl
  rw [this, DD, Matrix.blockDiagonal_mul]
  exact (Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _).symm

lemma DD_apply (h : Fin 3 → M7) (x y : Fin 3 × Fin 7) :
    DD h x y = if x.1 = y.1 then h x.1 x.2 y.2 else 0 := by
  simp [DD, Matrix.blockDiagonal_apply]

lemma DD_one : DD 1 = 1 := by
  ext x y; rw [DD_apply, Matrix.one_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;>
    simp [h1, h2, Matrix.one_apply, Prod.ext_iff]

lemma DD_inj {h h' : Fin 3 → M7} (e : DD h = DD h') : h = h' := by
  funext k; ext i j
  have := congrFun (congrFun e (k, i)) (k, j)
  simpa [DD_apply] using this

lemma DD_tr (h : Fin 3 → M7) : (DD h)ᵀ = DD (fun k => (h k)ᵀ) := by
  ext x y; rw [transpose_apply, DD_apply, DD_apply]
  by_cases h1 : x.1 = y.1
  · simp [h1]
  · simp [h1, Ne.symm h1]

lemma DD_diag (s : Fin 3 → Fin 7 → ℝ) :
    DD (fun k => diagonal (s k)) = diagonal (fun x => s x.1 x.2) := by
  ext x y; rw [DD_apply, diagonal_apply, diagonal_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2, Prod.ext_iff]

lemma DD_cont : Continuous DD := by
  refine continuous_matrix fun x y => ?_
  simp only [DD_apply]
  split_ifs
  · exact (continuous_apply x.1).matrix_elem x.2 y.2
  · exact continuous_const

def OO : Set M21ˣ := {g | TT * g.val = g.val * TT ∧ g.val.transpose * JM * g.val = JM}

lemma OO_mem {g : M21ˣ} (hg : g ∈ Subgroup.closure (connectedComponentIn OO 1)) : g ∈ OO := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact connectedComponentIn_subset _ _ hx
  | one => exact ⟨by simp, by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, ← Matrix.mul_assoc, hx.1, Matrix.mul_assoc, hy.1, Matrix.mul_assoc]
    · rw [Units.val_mul, transpose_mul]
      calc _ = y.valᵀ * (x.valᵀ * JM * x.val) * y.val := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hx.2, hy.2]
  | inv x _ hx =>
    have h1 : x.val * (x⁻¹).val = 1 := x.mul_inv
    have h2 : (x⁻¹).val * x.val = 1 := x.inv_mul
    refine ⟨?_, ?_⟩
    · calc _ = (x⁻¹).val * x.val * TT * (x⁻¹).val := by rw [h2, Matrix.one_mul]
        _ = (x⁻¹).val * (TT * x.val) * (x⁻¹).val := by rw [hx.1]; simp only [Matrix.mul_assoc]
        _ = (x⁻¹).val * TT * (x.val * (x⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.mul_one]
    · have h3 : ((x⁻¹).val)ᵀ * x.valᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
      calc _ = ((x⁻¹).val)ᵀ * (x.valᵀ * JM * x.val) * (x⁻¹).val := by rw [hx.2]
        _ = (((x⁻¹).val)ᵀ * x.valᵀ) * JM * (x.val * (x⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h3, Matrix.one_mul, Matrix.mul_one]

abbrev BB : Subgroup M21ˣ := Subgroup.closure (connectedComponentIn OO 1)

lemma exD : ∃ (c : BB →* (Fin 3 → M7)) (s : Fin 3 → Fin 7 → ℝ), Dat BB c s ∧ (∀ i, s 0 i = 1) ∧
    (∀ k, k ≠ 0 → ∀ i, s k i = if i < 4 then 1 else -1) ∧
    ∀ (b : BB) (d : Fin 7 → ℝ), (∀ k, c b k = diagonal d) →
      b.val.val = diagonal (fun x => d x.2) := by
  classical
  obtain ⟨S, r, s, hs0, hs1, hr, hT, hJ, hS⟩ := exS
  have ss : ∀ k i, s k i * s k i = 1 := fun k i => by
    by_cases hk : k = 0
    · subst hk; rw [hs0]; norm_num
    · rw [hs1 k hk]; split_ifs <;> norm_num
  have jj : ∀ k, (diagonal (s k) : M7) * diagonal (s k) = 1 := fun k => by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact ss k i
  have JJ : (diagonal (fun x => s x.1 x.2) : M21) * diagonal (fun x => s x.1 x.2) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; exact ss _ _
  obtain ⟨S', e1⟩ : ∃ S', S' = (diagonal (fun x => s x.1 x.2) : M21) * Sᵀ * JM := ⟨_, rfl⟩
  have h1 : S' * S = 1 := by
    rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Sᵀ, hJ, JJ]
  have h2 : S * S' = 1 := mul_eq_one_comm.1 h1
  have hT' : S' * TT = diagonal (fun x => r x.1) * S' := by
    calc S' * TT = S' * TT * (S * S') := by rw [h2, Matrix.mul_one]
      _ = S' * (TT * S) * S' := by simp only [Matrix.mul_assoc]
      _ = (S' * S) * diagonal (fun x => r x.1) * S' := by rw [hT]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul]
  have hJ' : S'ᵀ * diagonal (fun x => s x.1 x.2) * S' = JM := by
    calc _ = S'ᵀ * (Sᵀ * JM * S) * S' := by rw [hJ]
      _ = (S * S')ᵀ * JM * (S * S') := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = JM := by rw [h2, transpose_one, Matrix.one_mul, Matrix.mul_one]
  let c0 : M21 → Fin 3 → M7 := fun g k => Matrix.of fun i j => (S' * g * S) (k, i) (k, j)
  have c0D : ∀ g, TT * g = g * TT → DD (c0 g) = S' * g * S := by
    intro g hg
    have hc : diagonal (fun x => r x.1) * (S' * g * S) =
        (S' * g * S) * diagonal (fun x => r x.1) := by
      calc _ = (diagonal (fun x => r x.1) * S') * g * S := by simp only [Matrix.mul_assoc]
        _ = S' * (TT * g) * S := by rw [← hT']; simp only [Matrix.mul_assoc]
        _ = S' * g * (TT * S) := by rw [hg]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hT]; simp only [Matrix.mul_assoc]
    ext x y
    rw [DD_apply]
    split_ifs with h
    · obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only at h
      subst h; rfl
    · have h3 := congrFun (congrFun hc x) y
      rw [diagonal_mul, mul_diagonal] at h3
      have h4 : (r x.1 - r y.1) * (S' * g * S) x y = 0 := by linear_combination h3
      exact ((mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (fun h' => h (hr h')))).symm
  let c : BB →* (Fin 3 → M7) := {
    toFun := fun b => c0 b.val.val
    map_one' := by
      apply DD_inj
      rw [c0D _ (by simp), DD_one]; simp [h1]
    map_mul' := fun a b => by
      apply DD_inj
      rw [DD_mul, c0D _ (OO_mem (a * b).2).1, c0D _ (OO_mem a.2).1, c0D _ (OO_mem b.2).1]
      calc _ = S' * a.val.val * 1 * b.val.val * S := by
            rw [Matrix.mul_one]; simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
        _ = _ := by rw [← h2]; simp only [Matrix.mul_assoc] }
  have cD : ∀ b : BB, DD (c b) = S' * b.val.val * S := fun b => c0D _ (OO_mem b.2).1
  have back : ∀ b : BB, b.val.val = S * DD (c b) * S' := fun b => by
    rw [cD]
    calc _ = (S * S') * b.val.val * (S * S') := by rw [h2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨c, s, ⟨?_, ?_, ?_, ?_⟩, hs0, hs1, ?_⟩
  · refine continuous_pi fun k => continuous_matrix fun i j => ?_
    have : Continuous fun b : BB => S' * b.val.val * S :=
      (continuous_const.mul (Units.continuous_val.comp continuous_subtype_val)).mul continuous_const
    exact this.matrix_elem (k, i) (k, j)
  · intro a b h
    refine Subtype.ext (Units.ext ?_)
    rw [back a, back b, h]
  · intro b k
    have h3 : DD (fun k => (c b k)ᵀ * diagonal (s k) * c b k) = DD (fun k => diagonal (s k)) := by
      have : (fun k => (c b k)ᵀ * diagonal (s k) * c b k) =
        (fun k => (c b k)ᵀ) * (fun k => diagonal (s k)) * c b := rfl
      rw [this, DD_mul, DD_mul, ← DD_tr, DD_diag, cD]
      calc _ = Sᵀ * (b.val.valᵀ * (S'ᵀ * diagonal (fun x => s x.1 x.2) * S') * b.val.val) * S := by
            rw [transpose_mul, transpose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ', (OO_mem b.2).2, hJ]
    exact congrFun (DD_inj h3) k
  · intro X _ A hA f hf hm ⟨a0, ha0, hfa⟩
    let gi : (Fin 3 → M7) → Fin 3 → M7 := fun h k => diagonal (s k) * (h k)ᵀ * diagonal (s k)
    have gic : Continuous gi := continuous_pi fun k => by
      have t : Continuous fun h : Fin 3 → M7 => h k := continuous_apply k
      exact (continuous_const.matrix_mul t.matrix_transpose).matrix_mul continuous_const
    have gi1 : ∀ a ∈ A, gi (f a) * f a = 1 := fun a ha => by
      funext k
      change diagonal (s k) * (f a k)ᵀ * diagonal (s k) * f a k = 1
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (f a k)ᵀ, hm a ha k, jj]
    have gi2 : ∀ a ∈ A, f a * gi (f a) = 1 := fun a ha => by
      funext k
      exact mul_eq_one_comm.1 (congrFun (gi1 a ha) k)
    have cancel : ∀ h h' : Fin 3 → M7, h * h' = 1 → S * DD h * S' * (S * DD h' * S') = 1 := by
      intro h h' e
      calc _ = S * DD h * (S' * S) * DD h' * S' := by simp only [Matrix.mul_assoc]
        _ = S * (DD h * DD h') * S' := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [← DD_mul, e, DD_one, Matrix.mul_one, h2]
    let u : A → M21ˣ := fun a => ⟨S * DD (f a) * S', S * DD (gi (f a)) * S',
      cancel _ _ (gi2 a a.2), cancel _ _ (gi1 a a.2)⟩
    have fc : Continuous fun a : A => f a := hf.comp_continuous continuous_subtype_val (fun a => a.2)
    have uc : Continuous u := by
      rw [Units.continuous_iff]
      exact ⟨(continuous_const.mul (DD_cont.comp fc)).mul continuous_const,
        (continuous_const.mul (DD_cont.comp (gic.comp fc))).mul continuous_const⟩
    have uO : ∀ a, u a ∈ OO := by
      intro a
      have t1 : diagonal (fun x => r x.1) * DD (f a) = DD (f a) * diagonal (fun x => r x.1) := by
        ext x y
        rw [diagonal_mul, mul_diagonal, DD_apply]
        split_ifs with h
        · rw [h]; ring
        · ring
      refine ⟨?_, ?_⟩
      · change TT * (S * DD (f a) * S') = S * DD (f a) * S' * TT
        calc _ = (TT * S) * DD (f a) * S' := by simp only [Matrix.mul_assoc]
          _ = S * (diagonal (fun x => r x.1) * DD (f a)) * S' := by
              rw [hT]; simp only [Matrix.mul_assoc]
          _ = S * DD (f a) * (diagonal (fun x => r x.1) * S') := by
              rw [t1]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← hT']; simp only [Matrix.mul_assoc]
      · change (S * DD (f a) * S')ᵀ * JM * (S * DD (f a) * S') = JM
        have t2 : (DD (f a))ᵀ * diagonal (fun x => s x.1 x.2) * DD (f a) =
            diagonal (fun x => s x.1 x.2) := by
          rw [DD_tr, ← DD_diag, ← DD_mul, ← DD_mul]
          congr 1; funext k; exact hm a a.2 k
        calc _ = S'ᵀ * ((DD (f a))ᵀ * (Sᵀ * JM * S) * DD (f a)) * S' := by
              rw [transpose_mul, transpose_mul]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hJ, t2, hJ']
    have hAc : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 hA
    have u1 : u ⟨a0, ha0⟩ = 1 := by
      refine Units.ext ?_
      change S * DD (f a0) * S' = 1
      rw [hfa, DD_one, Matrix.mul_one, h2]
    have uB : ∀ a, u a ∈ BB := fun a => Subgroup.subset_closure
      ((isPreconnected_range uc).subset_connectedComponentIn ⟨_, u1⟩
        (by rintro _ ⟨a, rfl⟩; exact uO a) ⟨a, rfl⟩)
    refine ⟨fun x => if h : x ∈ A then ⟨u ⟨x, h⟩, uB _⟩ else 1, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have : A.domRestrict (fun x => if h : x ∈ A then (⟨u ⟨x, h⟩, uB _⟩ : BB) else 1) =
          fun a => ⟨u a, uB a⟩ := by
        funext a; simp [Set.domRestrict]
      rw [this]; exact uc.subtype_mk _
    · intro a ha
      apply DD_inj
      rw [cD]
      simp only [ha, dif_pos]
      change S' * (S * DD (f a) * S') * S = _
      calc _ = (S' * S) * DD (f a) * (S' * S) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  · intro b d hd
    have h3 : c b = fun k => diagonal d := funext hd
    have h4 : S * diagonal (fun x => d x.2) = diagonal (fun x : Fin 3 × Fin 7 => d x.2) * S := by
      ext x y
      rw [mul_diagonal, diagonal_mul]
      by_cases h : x.2 = y.2
      · rw [h]; ring
      · rw [hS x y h]; ring
    rw [back b, h3, DD_diag (fun _ => d), h4, Matrix.mul_assoc, h2, Matrix.mul_one]

lemma dx : (rot 0 1 Real.pi * rot 2 3 Real.pi : M7) =
    diagonal (fun i => if i < 4 then (-1 : ℝ) else 1) := by
  ext a b
  rw [mul_rot]
  fin_cases a <;> fin_cases b <;> simp [rot]

lemma dy : (rot 0 1 Real.pi * rot 4 5 Real.pi : M7) =
    diagonal (fun i => if i < 2 ∨ i = 4 ∨ i = 5 then (-1 : ℝ) else 1) := by
  ext a b
  rw [mul_rot]
  fin_cases a <;> fin_cases b <;> simp [rot]

theorem fin' (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
    (p : G →* BB) (hs : Function.Surjective p) (hp : IsCoveringMap p) :
    Finite p.ker ∧ (∀ z ∈ p.ker, z ^ 2 = 1) ∧ ∃ x y : G,
      (p x).val.val = Matrix.diagonal (fun i : Fin 3 × Fin 7 => if i.2 < 4 then (-1 : ℝ) else 1) ∧
      (p y).val.val = Matrix.diagonal (fun i : Fin 3 × Fin 7 =>
        if i.2 < 2 ∨ i.2 = 4 ∨ i.2 = 5 then (-1 : ℝ) else 1) ∧
      x ^ 2 = 1 ∧ y ^ 2 ≠ 1 := by
  obtain ⟨c, s, D, hs0, hs1, hd⟩ := exD
  obtain ⟨h1, h2, x, y, hx, hy, h3, h4⟩ := core hs hp D hs0 hs1
  exact ⟨h1, h2, x, y, hd (p x) _ (fun k => (hx k).trans dx),
    hd (p y) _ (fun k => (hy k).trans dy), h3, h4⟩

theorem fin : OMA.R_mo_391321_R1.H2 := by
  intro G _ _ _ _ _ _ p hs hp
  exact fin' G p hs hp

end core

end OMA.P_mo_391321_R1_H2

theorem OMA.solution : OMA.R_mo_391321_R1.H2 := OMA.P_mo_391321_R1_H2.fin
