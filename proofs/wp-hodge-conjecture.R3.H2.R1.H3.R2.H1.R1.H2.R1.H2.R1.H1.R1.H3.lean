import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1

-- Credit: @drdedge
/-!
# Changing the top cochain on the incidence correspondence

Test the difference against an arbitrary functional killing boundaries.
Using the rear faces to evaluate that functional leaves a cycle of front
faces on the dual projective space, on which both cochains agree.
No extension of the test to an ambient differential form is needed.

The atom expansion, face splitting and signs below adapt @William7743's
Alexander–Whitney calculation with the order of evaluation reversed.
Source https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R1.H3.R1.H1.R2.lean
Original Hodge statement by @Hennyrick.
-/

noncomputable section
namespace FrontTransfer
open OMA.S_wp_hodge_conjecture Module Set
open scoped Classical BigOperators
variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j : ℕ}

theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

lemma split_faces {M : Type} [AddCommMonoid M] (d : t + p = j)
    (f : Fin (j+2) → M) :
    ∑ i, f i =
      (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (t+1), f ⟨p+i.val+1, by omega⟩) := by
  let e : Fin (p+1) ⊕ Fin (t+1) → Fin (j+2) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p+i.val+1, by omega⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (i|i) (a|a) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
        (try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]) <;> omega
    · intro i
      by_cases h : i.val ≤ p
      · exact ⟨.inl ⟨i.val, by omega⟩, rfl⟩
      · refine ⟨.inr ⟨i.val-p-1, by omega⟩, Fin.ext ?_⟩
        simp only [e,Sum.elim_inr]
        omega
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) f, Fintype.sum_sum_type]
  rfl

lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]


def fr (g : C(E,G)) (p t : ℕ) {j : ℕ} (d : t+p = j) (s : Simplex j E) : Simplex p G :=
  g.comp (s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (p+1) => (⟨i.val,by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩)

def bk (f : C(E,G)) (p t : ℕ) {j : ℕ} (d : t+p = j) (s : Simplex j E) : Simplex t G :=
  f.comp (s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (t+1) => (⟨p+i.val,by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩)

variable (g f : C(E,G))

lemma cut_faces
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr g p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr g (p+1) t (by omega) s) i.castSucc ∧
      bk f p t d (simplexFace s ⟨i.val, by omega⟩) = bk f (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr g p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr g p (t+1) (by omega) s ∧
      bk f p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk f p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr g (p+1) t (by omega) s) (Fin.last (p+1)) = fr g p (t+1) (by omega) s ∧
    simplexFace (bk f p (t+1) (by omega) s) 0 = bk f (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [fr,bk,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 3
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

def traceFront (p t : ℕ) {j : ℕ} (d : t+p=j) (L : Dual ℚ (Chain t G)) :
    Chain j E →ₗ[ℚ] Chain p G :=
  Finsupp.linearCombination ℚ (fun s =>
    L (Finsupp.single (bk f p t d s) 1) • Finsupp.single (fr g p t d s) (1 : ℚ))

lemma traceAtom (d : t+p=j) (L : Dual ℚ (Chain t G)) (s : Simplex j E) :
    traceFront g f p t d L (Finsupp.single s 1) =
    L (Finsupp.single (bk f p t d s) 1) • Finsupp.single (fr g p t d s) (1 : ℚ) := by
  simp [traceFront]

lemma trace_boundary (d : t+p=j) (L : Dual ℚ (Chain t G)) (c : Chain (j+1) E) :
    traceFront g f p t d L (boundary j c) =
      boundary p (traceFront g f (p+1) t (by omega) L c) +
      (-1:ℚ)^p • traceFront g f p (t+1) (by omega) (L.comp (boundary t)) c := by
  suffices he : (traceFront g f p t d L).comp (boundary j) =
      (boundary p).comp (traceFront g f (p+1) t (by omega) L) +
      (-1:ℚ)^p • traceFront g f p (t+1) (by omega) (L.comp (boundary t)) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces g f d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,traceAtom,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ,mul_neg_one,neg_smul,smul_eq_mul,← smul_smul]
  simp only [smul_neg]
  rw [smul_comm (L (Finsupp.single (bk f (p+1) t (by omega) s) 1)) ((-1:ℚ)^p)]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      rw [(hl i).1,(hl i).2]
      exact smul_comm _ _ _
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2,pow_add,mul_smul]

variable {I : Set E} {X P : Set G} {g f : C(E,G)}

lemma trace_in (hg : MapsTo g I P) (d : t+p=j) (L : Dual ℚ (Chain t G))
    {w : Chain j E} (hw : ChainIn I w) :
    ChainIn P (traceFront g f p t d L w) := by
  apply linear_in
  intro s hs
  rw [traceAtom]
  apply OMA.R_wp_hodge_conjecture_R3.scale_in
  apply single_in
  exact fun x => hg (hw s hs _)

lemma trace_cycle (hf : MapsTo f I X) (d : t+p=j) (L : Dual ℚ (Chain t G))
    (hL : ∀ c, ChainIn X c → L (boundary t c) = 0)
    {w : Chain j E} (hw : ChainIn I w) (zw : IsCycle w) :
    IsCycle (traceFront g f p t d L w) := by
  cases p with
  | zero => trivial
  | succ p =>
    cases j with
    | zero => omega
    | succ j =>
      change boundary j w = 0 at zw
      have z : traceFront g f p (t+1) (show t+1+p=j+1 by omega) (L.comp (boundary t)) w = 0 := by
        refine on_eq _ (0 : Chain (j+1) E →ₗ[ℚ] Chain p G) w ?_
        intro s hs
        rw [traceAtom,LinearMap.comp_apply,hL,zero_smul,LinearMap.zero_apply]
        apply single_in
        exact fun x => hf (hw s hs _)
      have eq := trace_boundary g f (show t+p=j by omega) L w
      rw [zw,map_zero,z,smul_zero,add_zero] at eq
      exact eq.symm

def response (g f : C(E,G)) (d : t+p=j) (q : Dual ℚ (Chain p G)) :
    Chain j E →ₗ[ℚ] Chain t G :=
  Finsupp.linearCombination ℚ (fun s =>
    Finsupp.single (bk f p t d s) (q (Finsupp.single (fr g p t d s) 1)))

lemma read (d : t+p=j) (L : Dual ℚ (Chain t G)) (q : Dual ℚ (Chain p G))
    (w : Chain j E) :
    L (response g f d q w) = q (traceFront g f p t d L w) := by
  suffices he : L.comp (response g f d q) = q.comp (traceFront g f p t d L) from
    DFunLike.congr_fun he w
  apply map_ext
  intro s
  rw [LinearMap.comp_apply,LinearMap.comp_apply,traceAtom,map_smul]
  simp only [response,Finsupp.linearCombination_single,one_smul]
  rw [← Finsupp.smul_single_one,map_smul]
  exact mul_comm _ _

lemma change_reading (hg : MapsTo g I P) (hf : MapsTo f I X)
    (d : t+p=j) (q r : Dual ℚ (Chain p G))
    (agree : ∀ c, ChainIn P c → IsCycle c → q c = r c)
    {w : Chain j E} (hw : ChainIn I w) (zw : IsCycle w) :
    ∃ v, ChainIn X v ∧ boundary t v = response g f d q w - response g f d r w := by
  let B : Submodule ℚ (Chain t G) :=
    { carrier := {c | ∃ v, ChainIn X v ∧ boundary t v = c}
      zero_mem' := ⟨0,OMA.R_wp_hodge_conjecture_R3.zero_in _ _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        exact ⟨a+b,OMA.R_wp_hodge_conjecture_R3.sum_in ha hb (Subset.refl _) (Subset.refl _),
          map_add _ _ _⟩
      smul_mem' := by
        rintro k _ ⟨a,ha,rfl⟩
        exact ⟨k • a,OMA.R_wp_hodge_conjecture_R3.scale_in ha k,map_smul _ _ _⟩ }
  change response g f d q w - response g f d r w ∈ B
  by_contra no
  obtain ⟨L,hn,hL⟩ := Submodule.exists_le_ker_of_notMem no
  have kill : ∀ v, ChainIn X v → L (boundary t v) = 0 :=
    fun v hv => hL (show boundary t v ∈ B from ⟨v,hv,rfl⟩)
  apply hn
  rw [map_sub,read,read,sub_eq_zero]
  exact agree _ (trace_in hg d L hw) (trace_cycle hf d L kill hw zw)

lemma proj_trace {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ∑ i, projPt z (i,i) = 1 := by
  simp only [projPt,← Finset.sum_div]
  apply div_self
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have hpos : 0 < ∑ j, Complex.normSq (z j) := Finset.sum_pos'
    (fun _ _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ i,Complex.normSq_pos.mpr hi⟩
  intro bad
  apply hpos.ne'
  have h := congrArg Complex.re bad
  simpa [Complex.re_sum,Complex.star_def,Complex.mul_conj] using h

end FrontTransfer

open FrontTransfer OMA.S_wp_hodge_conjecture Set

theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n p X _ N e P I f g d face a b R q r agree w hw zw
  have hg : MapsTo g I P := by
    rintro y ⟨u,v,hu,hv,_,_,h⟩
    refine ⟨v,hv,?_⟩
    funext i
    change _ = ∑ j, y (e.symm (j,i.1),e.symm (j,i.2))
    simp only [h,Equiv.apply_symm_apply,← Finset.sum_mul,proj_trace hu,one_mul]
  have hf : MapsTo f I X := by
    rintro y ⟨u,v,hu,hv,x,_,h⟩
    have eq : f y = projPt u := by
      funext i
      change (∑ j, y (e.symm (i.1,j),e.symm (i.2,j))) = _
      simp only [h,Equiv.apply_symm_apply,← Finset.mul_sum,proj_trace hv,mul_one]
    exact eq.symm ▸ x
  exact change_reading hg hf (show 2*p+2*n=d by dsimp [d]; omega) q r agree hw zw

end
