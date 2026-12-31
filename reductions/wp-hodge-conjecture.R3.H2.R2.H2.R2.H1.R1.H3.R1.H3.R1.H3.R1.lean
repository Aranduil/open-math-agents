import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1_H3_R1

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399991
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/408788
/-!
# Ordered descent for complementary numerical detection

Use the ordered faces of @William7743. Lower the class being tested
on its back face. Evaluate the detector from the lower degree on this
new class. This is the correct order for the complementary class to be
cut on its front face, by strict associativity on the three consecutive
blocks of vertices. No commutativity of the cup product is needed.

H1 asks that the two cuts descend to homology and preserve supported
classes. The front support assertion is @Zihanbubu's #408788. The back
assertion can be obtained by reversing simplices. H2 asks for numerical
detection only in the common kernel of the ambient degree-two cuts,
in positive degree. The zero-degree case is proved directly.
-/

open OMA.S_wp_hodge_conjecture Module
namespace OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let B := fun (j : ℕ) => Submodule.span ℚ
    {v : Chain (2*j) E | ∃ e, ChainIn X e ∧ boundary (2*j) e = v}
  let A := fun (T : Set E) (j : ℕ) =>
    Submodule.span ℚ {c : Chain (2*j) E |
      (∃ b, ChainIn T b ∧ boundary (2*j) b = c) ∨
      ∃ Y, Y ⊆ T ∧ SmallSupport n j Y ∧ ChainIn Y c ∧ IsCycle c}
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let front := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let back := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨2*j+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  ∀ j α, Z α →
    (B (j+1) ≤ (B j).comap (front j α) ∧ A X (j+1) ≤ (A X j).comap (front j α)) ∧
    (B (j+1) ≤ (B j).comap (back j α) ∧ A X (j+1) ≤ (A X j).comap (back j α))

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let B := fun (j : ℕ) => Submodule.span ℚ
    {v : Chain (2*j) E | ∃ e, ChainIn X e ∧ boundary (2*j) e = v}
  let A := fun (T : Set E) (j : ℕ) =>
    Submodule.span ℚ {c : Chain (2*j) E |
      (∃ b, ChainIn T b ∧ boundary (2*j) b = c) ∨
      ∃ Y, Y ⊆ T ∧ SmallSupport n j Y ∧ ChainIn Y c ∧ IsCycle c}
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let back := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨stdSimplex.map (fun i : Fin 3 => (⟨2*j+i.val, by omega⟩ : Fin (2*j+3))),
          stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨stdSimplex.map (fun i : Fin (2*j+1) => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let S := fun j => (A X j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let hit := fun (k l : ℕ) (w : Chain (2*l+2*k) E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*l+2*k) E =>
      let f : C(BarySimplex (2*k), BarySimplex (2*l+2*k)) :=
        ⟨stdSimplex.map (fun i : Fin (2*k+1) => (⟨i.val,by omega⟩ : Fin (2*l+2*k+1))),
          stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*l), BarySimplex (2*l+2*k)) :=
        ⟨stdSimplex.map (fun i : Fin (2*l+1) => (⟨2*k+i.val,by omega⟩ : Fin (2*l+2*k+1))),
          stdSimplex.continuous_map _⟩
      (Dual.eval ℚ (Q k) ((B k).mkQ (Finsupp.single (s.comp f) 1))).smulRight
        ((B l).mkQ (Finsupp.single (s.comp g) 1))) w
  ∀ k l, k+1+l=d → k+1<l →
    ∀ w : Chain (2*l+2*(k+1)) E, ChainIn X w → IsCycle w →
    ∀ a ∈ A X (k+1), a ∉ B (k+1) →
      (∀ α, Z α → back k α a ∈ B k) →
      ∃ f, hit (k+1) l w f ∈ S l ∧ f ((B (k+1)).mkQ a) ≠ 0

lemma weighted {E : Type} [TopologicalSpace E] {X : Set E}
    (φ : Chain 0 E →ₗ[ℚ] ℚ)
    (cl : ∀ b, ChainIn X b → φ (boundary 0 b) = 0)
    (j : ℕ) (w : Chain j E) (iw : ChainIn X w) (zw : IsCycle w) :
    let θ := fun (m : ℕ) (s : Simplex m E) =>
      φ (Finsupp.single (s.comp ⟨_root_.stdSimplex.map
        (fun i : Fin 1 => (⟨i.val,by omega⟩ : Fin (m+1))),
          _root_.stdSimplex.continuous_map _⟩) 1)
    let W := fun m => Finsupp.linearCombination ℚ
      (fun s : Simplex m E => θ m s • Finsupp.single s (1:ℚ))
    ChainIn X (W j w) ∧ IsCycle (W j w) := by
  intro θ W
  constructor
  · intro t ht u
    by_contra h
    apply ht
    unfold W; rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro s hs
    have ne : t ≠ s := fun e => h (e.symm ▸ iw _ (Finsupp.mem_support_iff.mp hs) u)
    simp [Finsupp.single_eq_of_ne ne]
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j w = 0 at zw
    change boundary j (W (j+1) w) = 0
    have coh (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ X) (i : Fin (j+2)) :
        θ j (simplexFace s i) = θ (j+1) s := by
      let h : Fin 2 → Fin (j+2) := fun t => if t=0 then 0 else i.succAbove 0
      let e : Simplex 1 E := s.comp ⟨_root_.stdSimplex.map h,
        _root_.stdSimplex.continuous_map _⟩
      have he : ChainIn X (Finsupp.single e (1:ℚ)) := by
        intro t ht
        by_cases q : t=e
        · subst t; exact fun _ => hs _
        · exact (ht (Finsupp.single_eq_of_ne q)).elim
      have a := cl _ he
      rw [boundary,Finsupp.linearCombination_single,one_smul,Fin.sum_univ_two] at a
      norm_num [Finsupp.single_neg] at a
      have h0 : simplexFace e 0 = (simplexFace s i).comp
          ⟨_root_.stdSimplex.map (fun t : Fin 1 => (⟨t.val,by omega⟩ : Fin (j+1))),
            _root_.stdSimplex.continuous_map _⟩ := by
        apply ContinuousMap.ext
        intro x
        simp only [simplexFace,e,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
          _root_.stdSimplex.map_comp_apply]
        congr 2
        funext t
        fin_cases t
        simp [h,Function.comp]
      have h1 : simplexFace e 1 = s.comp
          ⟨_root_.stdSimplex.map (fun t : Fin 1 => (⟨t.val,by omega⟩ : Fin (j+2))),
            _root_.stdSimplex.continuous_map _⟩ := by
        apply ContinuousMap.ext
        intro x
        simp only [simplexFace,e,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
          _root_.stdSimplex.map_comp_apply]
        congr 2
        funext t
        fin_cases t
        simp [h,Function.comp]
      rw [h0,h1] at a
      exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using a)
    rw [← show W j (boundary j w) = 0 by rw [zw,map_zero]]
    conv_lhs => unfold W; rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
    conv_rhs => rw [boundary,Finsupp.linearCombination_apply ℚ w,Finsupp.sum,map_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [map_smul,map_smul,map_smul,boundary,Finsupp.linearCombination_single,one_smul,
      Finset.smul_sum,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold W; rw [Finsupp.linearCombination_single,coh s (iw _ (Finsupp.mem_support_iff.mp hs)) i,
      smul_comm]
    simp

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1_H3_R1.H3 := by
  intro cuts primitive n d X sm E B A S Q hit
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let front := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let back := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨2*j+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let P := fun (k l N : ℕ) (_h : 2*l+2*k=N) =>
    Finsupp.linearCombination ℚ (fun s : Simplex N E =>
      let f : C(BarySimplex (2*k), BarySimplex N) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨i.val,by omega⟩ : Fin (N+1))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*l), BarySimplex N) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*l+1) => (⟨2*k+i.val,by omega⟩ : Fin (N+1))),
          _root_.stdSimplex.continuous_map _⟩
      (Dual.eval ℚ (Q k) ((B k).mkQ (Finsupp.single (s.comp f) 1))).smulRight
        ((B l).mkQ (Finsupp.single (s.comp g) 1)))
  have detect (k l : ℕ) (total : k+l=d) (lt : k<l) (N : ℕ) (e : 2*l+2*k=N)
      (w : Chain N E) (iw : ChainIn X w) (zw : IsCycle w) :
      ∀ x ∈ S k, x ≠ 0 → ∃ f, P k l N e w f ∈ S l ∧ f x ≠ 0 := by
    induction k generalizing l with
    | zero =>
      intro x _ nx
      obtain ⟨f,nf⟩ := Module.Projective.exists_dual_ne_zero ℚ nx
      refine ⟨f,?_,nf⟩
      rw [Nat.zero_add] at total
      subst l
      simp only [Nat.mul_zero,Nat.add_zero] at e
      subst N
      let φ := f.comp (B 0).mkQ
      have cl (b : Chain 1 E) (ib : ChainIn X b) : φ (boundary 0 b) = 0 := by
        have h : boundary 0 b ∈ B 0 := Submodule.subset_span ⟨b,ib,rfl⟩
        unfold φ
        rw [LinearMap.comp_apply,Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero (B 0)).mpr h,map_zero]
      let W := Finsupp.linearCombination ℚ (fun s : Simplex (2*d) E =>
        φ (Finsupp.single (s.comp ⟨_root_.stdSimplex.map
          (fun i : Fin 1 => (⟨i.val,by omega⟩ : Fin (2*d+1))),
            _root_.stdSimplex.continuous_map _⟩) 1) • Finsupp.single s (1:ℚ))
      have h : ChainIn X (W w) ∧ IsCycle (W w) := weighted φ cl _ w iw zw
      refine Submodule.mem_map.mpr ⟨W w,Submodule.subset_span (Or.inr
        ⟨X,Set.Subset.rfl,OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2.smoothProj_smallSupport
          n d X sm,h.1,h.2⟩),?_⟩
      clear iw zw h
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,LinearMap.add_apply]
      | single s a =>
        unfold W P
        rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,
          map_smul,map_smul,LinearMap.smul_apply]
        have q : s.comp ⟨_root_.stdSimplex.map
            (fun i : Fin (2*d+1) => (⟨2*0+i.val,by omega⟩ : Fin (2*d+1))),
            _root_.stdSimplex.continuous_map _⟩ = s := by
          apply ContinuousMap.ext
          intro u
          change s (_root_.stdSimplex.map (fun i : Fin (2*d+1) =>
            (⟨2*0+i.val,by omega⟩ : Fin (2*d+1))) u) = s u
          rw [show (fun i : Fin (2*d+1) =>
            (⟨2*0+i.val,by omega⟩ : Fin (2*d+1))) = id by
              funext i; apply Fin.ext; simp, _root_.stdSimplex.map_id_apply]
        dsimp only
        rw [q]
        rfl
    | succ k ih =>
      intro x hx nx
      obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hx
      by_cases prim : ∀ α, Z α → back k α a ∈ B k
      · subst N
        exact primitive n d X sm k l total lt w iw zw a ha
          (fun h => nx ((Submodule.Quotient.mk_eq_zero _).mpr h)) prim
      push Not at prim
      obtain ⟨α,cl,ne⟩ := prim
      obtain ⟨bw,aw⟩ := (cuts n d X sm k α cl).2
      obtain ⟨fw,hw⟩ := (cuts n d X sm l α cl).1
      let R := (B (k+1)).mapQ (B k) (back k α) bw
      let L := (B (l+1)).mapQ (B l) (front l α) fw
      have hy : (B k).mkQ (back k α a) ∈ S k :=
        Submodule.mem_map.mpr ⟨_,aw ha,rfl⟩
      have ny : (B k).mkQ (back k α a) ≠ 0 :=
        fun h => ne ((Submodule.Quotient.mk_eq_zero _).mp h)
      have e' : 2*(l+1)+2*k=N := by omega
      obtain ⟨f,hf,nf⟩ := ih (l+1) (by omega) (by omega) e' _ hy ny
      refine ⟨f.comp R,?_,nf⟩
      have compat (z : Chain N E) :
          P (k+1) l N e z (f.comp R) = L (P k (l+1) N e' z f) := by
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv =>
          rw [map_add,LinearMap.add_apply,hu,hv,map_add,LinearMap.add_apply,map_add]
        | single s a =>
          unfold P
          rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,
            LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
          congr 1
          simp only [LinearMap.smulRight_apply,Dual.eval_apply,LinearMap.comp_apply]
          let part := fun {m : ℕ} (t : Simplex m E) (i j : ℕ) (_h : i+j ≤ m) =>
            t.comp ⟨_root_.stdSimplex.map
              (fun v : Fin (j+1) => (⟨i+v.val,by omega⟩ : Fin (m+1))),
              _root_.stdSimplex.continuous_map _⟩
          have trans (i j a b : ℕ) (h : i+j≤N) (g : a+b≤j) (t : ℕ) (u : i+a=t) :
              part (part s i j h) a b g = part s t b (by omega) := by
            apply ContinuousMap.ext
            intro x
            simp only [part,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
              _root_.stdSimplex.map_comp_apply]
            congr 2
            funext v
            apply Fin.ext
            simp only [Function.comp_apply]
            omega
          have raw (m : ℕ) (t : Simplex (2*m+2) E) :
              back m α (Finsupp.single t 1) =
                α (Finsupp.single (part t (2*m) 2 le_rfl) 1) •
                  Finsupp.single (part t 0 (2*m) (by omega)) 1 ∧
              front m α (Finsupp.single t 1) =
                α (Finsupp.single (part t 0 2 (by omega)) 1) •
                  Finsupp.single (part t 2 (2*m) (by omega)) 1 := by
            simp only [front,back,part,Finsupp.linearCombination_single,one_smul,
              Nat.zero_add,and_self]
          have evR (c : Chain (2*(k+1)) E) :
              R ((B (k+1)).mkQ c) = (B k).mkQ (back k α c) := rfl
          have evL (c : Chain (2*(l+1)) E) :
              L ((B (l+1)).mkQ c) = (B l).mkQ (front l α c) := rfl
          have frontPart (m : ℕ) (h : m ≤ N) : s.comp ⟨_root_.stdSimplex.map
              (fun v : Fin (m+1) => (⟨v.val,by omega⟩ : Fin (N+1))),
              _root_.stdSimplex.continuous_map _⟩ = part s 0 m (by omega) := by
            simp only [part,Nat.zero_add]
          rw [frontPart (2*(k+1)) (by omega),frontPart (2*k) (by omega),evR,map_smul,evL]
          rw [(raw k _).1,(raw l _).2]
          simp only [map_smul,smul_smul,smul_eq_mul]
          rw [trans 0 (2*(k+1)) (2*k) 2 (by omega) (by omega) (2*k) (by omega),
            trans 0 (2*(k+1)) 0 (2*k) (by omega) (by omega) 0 rfl,
            trans (2*k) (2*(l+1)) 0 2 (by omega) (by omega) (2*k) rfl,
            trans (2*k) (2*(l+1)) 2 (2*l) (by omega) (by omega) (2*(k+1)) rfl,
            mul_comm (α _) (f _)]
      rw [compat]
      obtain ⟨b,hb,eq⟩ := Submodule.mem_map.mp hf
      rw [← eq]
      exact Submodule.mem_map.mpr ⟨_,hw hb,rfl⟩
  exact fun k l total lt => detect k l total lt _ rfl

end OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1_H3_R1_H3_R1
