import OMAReductions.R_arxiv_2603_24915_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# An elementary independence test using conjugate unipotents
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

For b(U,A) = tr(U A U A⁻¹) - 2, replacing A by A² multiplies b by
tr(A)²/det(A). The set of powers n for which tr(U^n A U A⁻¹)² = 4
determines b. A normal-subgroup argument compares these tests across
the two representations. This avoids a classification of automorphisms.
-/
noncomputable section
namespace DegreeBound
open Matrix
open scoped MatrixGroups commutatorElement
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {r s : G →* GL (Fin 2) (ZMod p)}
  {U : Matrix (Fin 2) (Fin 2) (ZMod p)}

/-- A subgroup has enough lifts at p. -/
def Covers (r : G →* GL (Fin 2) (ZMod p)) (H : Subgroup G) : Prop :=
  ∀ g : SL(2,ZMod p), ∃ σ ∈ H, r σ = g.toGL

def Uni (U : Matrix (Fin 2) (Fin 2) (ZMod p)) := U.det = 1 ∧ U.trace = 2

theorem nz (p5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  have h (k : ℕ) (k0 : 0 < k) (k5 : k < 5) : (k : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt k0 (by omega))
  exact_mod_cast And.intro (h 2 (by omega) (by omega)) (h 3 (by omega) (by omega))

theorem perf (p5 : 5 ≤ p) : commutator SL(2,ZMod p) = ⊤ :=
  SL2.commutator_eq_top (nz p5).1 fun e => (nz p5).2 (by linear_combination e)

theorem of_comm {H : Subgroup G} (p5 : 5 ≤ p)
    (h : ∀ a b : SL(2,ZMod p), ∃ σ ∈ H, r σ = (⁅a,b⁆).toGL) : Covers r H := by
  have le : commutator SL(2,ZMod p) ≤ (H.map r).comap SpecialLinearGroup.toGL :=
    Subgroup.commutator_le.mpr fun a _ b _ => h a b
  rw [perf p5] at le
  exact fun g => le trivial

theorem ch (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : M*M = M.trace • M - M.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two,det_fin_two,mul_apply] <;> ring

theorem pw (p5 : 5 ≤ p) (d : U.det = 1) (t : U.trace^2 = 4) : U^p = (U.trace/2) • 1 := by
  have two := (nz p5).1
  obtain ⟨c,e⟩ : ∃ c, U.trace = 2*c := ⟨_,(mul_div_cancel₀ _ two).symm⟩
  have c2 : c^2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 two) (by rw [← mul_pow,← e,t]; ring)
  have n : (U - c • 1)^2 = 0 := by
    simp only [sq,sub_mul,mul_sub,ch,d,e,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
    linear_combination (norm := module) c2 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  have a := add_pow_char_of_commute p ((Commute.one_right (U - c • 1)).smul_right c)
  rw [sub_add_cancel,pow_eq_zero_of_le hp.out.two_le n,zero_add,smul_pow,one_pow,ZMod.pow_card] at a
  rw [a,e,mul_div_cancel_left₀ _ two]

theorem upow (h : Uni U) (n : ℕ) : U^n = 1 + (n : ZMod p) • (U-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (U-1)*U = U-1 := by
      simp only [sub_mul,ch,h.1,h.2,one_mul]
      module
    rw [pow_succ,ih,add_mul,one_mul,smul_mul_assoc,e,Nat.cast_succ]
    module

theorem uni_of_pow (e : U^p = 1) : Uni U :=
  ⟨by simpa [det_pow] using congrArg det e,by simpa [ZMod.trace_pow_card] using congrArg trace e⟩

theorem sq_tr (h : Uni U) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((U-1)*A^2).trace = A.trace * ((U-1)*A).trace := by
  simp [sq,ch,mul_sub,h.2]

theorem word (h : Uni U) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) :
    (U^n*A*U*A.adjugate).trace = 2*A.det - n*((U-1)*A).trace^2 := by
  have e : U 1 1 = 2 - U 0 0 := by rw [← h.2,trace_fin_two]; ring
  have d := h.1
  rw [det_fin_two,e] at d
  rw [upow h]
  simp [adjugate_fin_two,trace_fin_two,det_fin_two,mul_apply,one_apply,e]
  linear_combination -(n:ZMod p) * (A 0 0^2 + 2*A 0 1*A 1 0 + A 1 1^2) * d

theorem word_r (r : G →* GL (Fin 2) (ZMod p)) {x : G} (u : Uni (r x).val) (z : G) (n : ℕ) :
    (r (x^n*z*x*z⁻¹)).val.det = 1 ∧
    (r (x^n*z*x*z⁻¹)).val.trace = 2 - n*((((r x).val-1)*(r z).val).trace^2/(r z).val.det) := by
  have e : (r (x^n*z*x*z⁻¹)).val = (r x).val^n * (r z).val * (r x).val * (r z).val⁻¹ := by simp
  have d := GeneralLinearGroup.det_ne_zero (r z)
  rw [e,det_mul,det_mul,det_mul,det_pow,u.1,det_nonsing_inv,inv_def,Ring.inverse_eq_inv',
    mul_smul_comm,trace_smul,word u,smul_eq_mul]
  constructor
  · simp [d]
  · field_simp

theorem has_lift (h : Covers r ⊤) (s : G →* GL (Fin 2) (ZMod p)) (u : Uni U) :
    ∃ x, (r x).val = U ∧ Uni (s x).val := by
  obtain ⟨σ,-,f⟩ := h ⟨U,u.1⟩
  have e : (p^2-1)*(p-1)*p = Nat.card (GL (Fin 2) (ZMod p)) := by
    have a : p^2-p = (p-1)*p := by rw [Nat.sub_mul,one_mul,sq]
    rw [card_GL_field,ZMod.card,Fin.prod_univ_two]
    simp [a,mul_assoc]
  have one : (((p^2-1)*(p-1) : ℕ) : ZMod p) = 1 := by
    simp [Nat.cast_sub,hp.out.one_le,Nat.one_le_pow,hp.out.pos]
  refine ⟨σ^((p^2-1)*(p-1)),?_,uni_of_pow ?_⟩
  · rw [map_pow,f,Units.val_pow_eq_pow_val]
    change U^_ = U
    rw [upow u,one,one_smul,add_sub_cancel]
  · rw [← Units.val_pow_eq_pow_val,map_pow,← pow_mul,e,pow_card_eq_one',Units.val_one]

theorem scalar_test (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ U : Matrix (Fin 2) (Fin 2) (ZMod p), Uni U → ((U-1)*A).trace = 0) :
    A.trace^2 = 4*A.det := by
  have u := h !![1,1;0,1] (by norm_num [Uni,det_fin_two,trace_fin_two])
  have v := h !![1,0;1,1] (by norm_num [Uni,det_fin_two,trace_fin_two])
  have w := h !![2,1;-1,0] (by norm_num [Uni,det_fin_two,trace_fin_two])
  simp [trace_fin_two,mul_apply,one_apply] at u v w
  rw [u,v] at w
  rw [trace_fin_two,det_fin_two,u,v]
  linear_combination (A 0 0 - A 1 1) * w

theorem twins (p5 : 5 ≤ p) {a b : ZMod p}
    (h : ∀ n : ZMod p, (2-n*a)^2 = 4 ↔ (2-n*b)^2 = 4) : a = b := by
  obtain ⟨two,three⟩ := nz p5
  by_cases ha : a = 0
  · by_contra hb
    have t := (h b⁻¹).1 (by rw [ha]; ring)
    rw [inv_mul_cancel₀ (ha ▸ Ne.symm hb)] at t
    exact three (by linear_combination -t)
  have e := inv_mul_cancel₀ ha
  have A := (h (4*a⁻¹)).1 (by rw [mul_assoc,e]; ring)
  have q : (2:ZMod p)^4 * (a⁻¹*b*(a⁻¹*b-1)) = 0 := by linear_combination A
  rcases mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (pow_ne_zero 4 two)) with c | c
  · have B := (h a⁻¹).2 (by rw [c]; ring)
    rw [e] at B
    exact absurd (by linear_combination -B) three
  · linear_combination (-a) * c + b * e

theorem crit (p5 : 5 ≤ p) (h : Covers r ⊤) (bad : ¬ Covers r s.ker) (x : G)
    (dr : (r x).val.det = 1) (ds : (s x).val.det = 1) (hs : (s x).val.trace^2 = 4) :
    (r x).val.trace^2 = 4 := by
  let N : Subgroup SL(2,ZMod p) :=
    (((Subgroup.center _).comap s).map r).comap SpecialLinearGroup.toGL
  have hN : N.Normal := ⟨fun a ⟨y,hy,e⟩ b => by
    obtain ⟨w,-,f⟩ := h b
    exact ⟨w*y*w⁻¹,(Subgroup.normal_comap s).conj_mem _ hy _,by simp [e,f]⟩⟩
  have := ProjectiveSpecialLinearGroup.rank_two_simple (F := ZMod p) (by simp; omega)
  have φ := QuotientGroup.mk'_surjective (Subgroup.center SL(2,ZMod p))
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (hN.map _ φ) with c | c
  · rw [Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at c
    let a : SL(2,ZMod p) := ⟨_,dr⟩
    have m : a^p ∈ N := ⟨x^p,Subgroup.mem_center_iff.mpr
      fun B => Units.ext (by simp [pw p5 ds hs]),Units.ext (by rw [map_pow]; rfl)⟩
    obtain ⟨u,hu,eu⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp (c m)
    have t := congrArg (fun M => M.trace) eu
    simp [ZMod.trace_pow_card] at t
    rw [Fintype.card_fin] at hu
    rw [← t]
    linear_combination 4*hu
  · have t := congrArg (Subgroup.comap (QuotientGroup.mk' _)) c
    rw [Subgroup.comap_map_eq,QuotientGroup.ker_mk'] at t
    have le := hN.commutator_le_of_self_sup_commutative_eq_top t inferInstance
    rw [perf p5] at le
    refine absurd (of_comm p5 fun a b => ?_) bad
    obtain ⟨y,hy,e⟩ := le (Subgroup.mem_top a)
    obtain ⟨t,-,f⟩ := le (Subgroup.mem_top b)
    refine ⟨⁅y,t⁆,?_,by rw [map_commutatorElement,e,f,map_commutatorElement]⟩
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hy _).symm

theorem swap_kernel (p5 : 5 ≤ p) (h : Covers r ⊤) (kc : Covers s r.ker) : Covers r s.ker :=
  of_comm p5 fun a b => by
  obtain ⟨σ,-,e⟩ := h a
  obtain ⟨τ,-,f⟩ := h b
  have d : GeneralLinearGroup.det (s ⁅σ,τ⁆) = 1 := by
    rw [map_commutatorElement,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  obtain ⟨γ,k,act⟩ := kc ⟨_,congrArg Units.val d⟩
  have q : s γ = s ⁅σ,τ⁆ := act.trans (Units.ext rfl)
  refine ⟨⁅σ,τ⁆*γ⁻¹,?_,?_⟩
  · rw [MonoidHom.mem_ker,map_mul,map_inv,q,mul_inv_cancel]
  · rw [map_mul,map_inv,MonoidHom.mem_ker.mp k,inv_one,mul_one,map_commutatorElement,e,f,
      map_commutatorElement]

theorem final (p5 : 5 ≤ p) (h : Covers r ⊤) (j : Covers s ⊤) (z : G)
    (d : (r z).val.det = (s z).val.det) (ne : (r z).val.trace^2 ≠ (s z).val.trace^2) :
    Covers r s.ker := by
  by_contra bad
  have bad' : ¬ Covers s r.ker := fun c => bad (swap_kernel p5 h c)
  have K (x : G) (u : Uni (r x).val) (v : Uni (s x).val) :
      (((r x).val-1)*(r z).val).trace = 0 ∧ (((s x).val-1)*(s z).val).trace = 0 := by
    have P (w : G) (dw : (r w).val.det = (s w).val.det) :
        (((r x).val-1)*(r w).val).trace^2 = (((s x).val-1)*(s w).val).trace^2 := by
      have e := twins p5 (a := (((r x).val-1)*(r w).val).trace^2/(r w).val.det)
        (b := (((s x).val-1)*(s w).val).trace^2/(s w).val.det) fun n => by
        have f := word_r r u w n.val
        have g := word_r s v w n.val
        rw [ZMod.natCast_zmod_val] at f g
        rw [← f.2,← g.2]
        exact ⟨crit p5 j bad' _ g.1 f.1,crit p5 h bad _ f.1 g.1⟩
      rwa [← dw,div_left_inj' (GeneralLinearGroup.det_ne_zero _)] at e
    have a := P z d
    have b := P (z^2) (by simp [d])
    simp only [map_pow,Units.val_pow_eq_pow_val,sq_tr u,sq_tr v,mul_pow,← a] at b
    have c : (((r x).val-1)*(r z).val).trace^2 = 0 := by_contra fun c => ne (mul_right_cancel₀ c b)
    exact ⟨sq_eq_zero_iff.mp c,sq_eq_zero_iff.mp (a ▸ c)⟩
  have R := scalar_test (r z).val fun U hU => by
    obtain ⟨x,rfl,v⟩ := has_lift h s hU
    exact (K x hU v).1
  have S := scalar_test (s z).val fun V hV => by
    obtain ⟨x,rfl,u⟩ := has_lift j r hV
    exact (K x u hV).2
  exact ne (by rw [R,S,d])

end DegreeBound

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro p hp p5 r s h j z d ne
  have : Fact p.Prime := ⟨hp⟩
  exact DegreeBound.final (r := r) (s := s) p5
    (fun a => (h a).imp fun _ => .intro trivial)
    (fun a => (j a).imp fun _ => .intro trivial) z d ne
