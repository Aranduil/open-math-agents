import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/
-- CurvePeriods.Bridge.Amp
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Pace Seed Moment
open scoped Matrix Matrix.Norms.Operator Kronecker
public def spare (L:ℕ):ℕ:= (2 ^ (L ^ 2)) ^ 30
public def copies (L:ℕ):ℕ:= spare L + 1
public abbrev Rep (L:ℕ):= Fin (copies L)
variable {L:ℕ}
namespace Tiles
variable (t:Tiles)
public abbrev Tracks (L:ℕ):= Rep L→ t.Track
public abbrev Origins (L:ℕ):= Rep L→ t.D × t.Start
public abbrev wire (L:ℕ):= Fintype.card (t.Origins L)
public abbrev Code (L:ℕ):= Fin (t.wire L)
public abbrev Rest (L:ℕ):= Fin (spare L)→ t.Track
public abbrev Deck (p:Pace L):= t.Head p × t.Tracks L
public abbrev bundle (p:Pace L) [NeZero (M p)]:Bundle where
  A:= t.Head p
  W:= t.Code L
public def Ride (u:t.Start→ t.P) (x' x:t.Pos):Prop :=
  ∃ a d,x = (t.start a,d) ∧ x' = (u a,d)
public def Scored (u:t.Start→ t.P):Prop :=
  ∃ c:ℂ,∀ a,t.score (u a) = t.score (t.start a) + c
theorem scored_start:t.Scored t.start :=
  ⟨0,by simp⟩
public def dest (u:t.Start→ t.P) (x:t.Origins L):t.Tracks L :=
  fun j ↦ ((x j).1,u (x j).2)
public def motion (L:ℕ) (u:t.Start→ t.P):Matrix (t.Tracks L) (t.Tracks L) ℂ :=
  send ℂ (t.dest u) * read ℂ (t.dest t.start)
theorem route_motion (u:t.Start→ t.P) (j:Rep L) :
    Routed (fun v' v ↦ t.Ride u (v' j).swap (v j).swap) (t.motion L u):= by
  intro v' v h
  erw [motion,Matrix.mul_apply] at h
  obtain ⟨x,-,hx⟩:= Finset.exists_ne_zero_of_sum_ne_zero h
  rw [send_apply,read_apply] at hx
  split_ifs at hx <;> simp at hx
  subst v' v
  exact ⟨(x j).2,(x j).1,rfl,rfl⟩
section
variable {t} {u:t.Start→ t.P}
theorem Scored.injective (h:t.Scored u):Function.Injective u:= by
  obtain ⟨c,hc⟩:= h
  exact fun a b hab ↦ t.inj
    (add_right_cancel ((hc a).symm.trans ((congrArg _ hab).trans (hc b))))
theorem Scored.dest (h:t.Scored u):Function.Injective (t.dest (L:= L) u):= by
  intro x y hxy
  funext j
  have h1:= congrArg Prod.fst (congrFun hxy j)
  have h2:= congrArg Prod.snd (congrFun hxy j)
  exact Prod.ext h1 (h.injective h2)
theorem Scored.norm_motion (h:t.Scored u):‖t.motion L u‖ ≤ 1 :=
  (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_send ℂ h.dest)).trans (norm_read ..))
end
private theorem project_inj {S V:Type} [Finite S] [AddCommGroup V] [Module ℂ V]
    {v:S→ V} (hv:Function.Injective v) :
    ∃ f:Module.Dual ℂ V,Function.Injective (f ∘ v):= by
  obtain ⟨f,hf⟩:= Module.exists_dual_forall_apply_ne_zero (K:= ℂ)
    (fun x:{x:S × S // x.1 ≠ x.2} ↦ v x.val.1 - v x.val.2)
    (fun x ↦ sub_ne_zero.mpr (hv.ne x.property))
  refine ⟨f,fun a b hab ↦ by_contra fun h ↦ hf ⟨(a,b),h⟩ ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr hab
public structure Score (L:ℕ) where
  value:t.Tracks L→ ℂ
  inj:Function.Injective (value ∘ t.dest t.start)
  ride {u}:t.Scored u→ ∃ c:ℂ,∀ x,value (t.dest u x) = value (t.dest t.start x) + c
public instance score_nonempty (L:ℕ):Nonempty (t.Score L):= by
  let θ:t.D ↪ ℂ :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding ℂ))
  let v (w:t.Tracks L) (j:Rep L):= (θ (w j).1,t.score (w j).2)
  have hv:Function.Injective (v ∘ t.dest t.start):= by
    intro x y h
    funext j
    have h1:= congrArg Prod.fst (congrFun h j)
    have h2:= congrArg Prod.snd (congrFun h j)
    exact Prod.ext (θ.injective h1) (t.inj h2)
  obtain ⟨f,hf⟩:= project_inj hv
  refine ⟨f ∘ v,hf,?_⟩
  rintro u ⟨c,hc⟩
  refine ⟨f (fun _ ↦ (0,c)),fun x ↦ ?_⟩
  rw [Function.comp_apply,Function.comp_apply,← map_add]
  exact congrArg f (funext fun j ↦ Prod.ext (add_zero _).symm (hc (x j).2))
public def meter (L:ℕ):t.Score L:= Classical.ofNonempty
public def sendCode (L:ℕ) (ξ:ℂ):Matrix (t.Tracks L) (t.Code L) ℂ :=
  deploy _ (t.dest t.start) (t.meter L).value ξ
public def readCode (L:ℕ) (ξ:ℂ):Matrix (t.Code L) (t.Tracks L) ℂ :=
  decoder _ (t.meter L).value ξ
theorem code_light (L:ℕ) :
    ∀ᶠ p in fast L,∀ ξ:ℂ,‖ξ‖ = 1 →
      ‖t.sendCode L ξ‖ ≤ Real.exp p.light ∧ ‖t.readCode L ξ‖ ≤ Real.exp p.light:= by
  refine Filter.Eventually.mp (Filter.Eventually.and (Sublight.const _).bound_one
    (Sublight.const _).bound_one) (Filter.Eventually.of_forall fun p h ξ hξ ↦
      ⟨(norm_deploy _ t.scored_start.dest _ hξ).trans h.1,(norm_decoder _ _ hξ).trans h.2⟩)
public def stepCode (L:ℕ) (u:t.Start→ t.P):ℂ :=
  let x:t.Origins L:= Classical.ofNonempty
  (t.meter L).value (t.dest u x) - (t.meter L).value (t.dest t.start x)
theorem Scored.code {t:Tiles} {u:t.Start→ t.P} (h:t.Scored u) (L:ℕ)
    {ξ:ℂ} (hξ:ξ ≠ 0) :
    t.readCode L ξ * t.motion L u * t.sendCode L ξ =
      (translateMat _ _ (ξ * t.stepCode L u))ᵀ:= by
  classical
  apply via_move le_rfl (t.meter L).inj (dest:= t.dest u) _ _ hξ
  · erw [motion,Matrix.mul_assoc,read_send t.scored_start.dest,Matrix.mul_one]
  · obtain ⟨c,hc⟩:= (t.meter L).ride h
    have:t.stepCode L u = c:= sub_eq_iff_eq_add'.mpr (hc _)
    rw [this]; exact hc
public def expose (j:Rep L):t.Tracks L ≃ t.Track × t.Rest L :=
  (Fin.insertNthEquiv (n:= spare L) (fun _ ↦ t.Track) j).symm
theorem active (j:Rep L) (v:t.Tracks L):(t.expose j v).1 = v j:= rfl
variable (p:Pace L) (j:Rep L)
public def layer:t.Deck p ≃ t.Slot p × t.Rest L :=
  ((Equiv.refl _).prodCongr (t.expose j)).trans (Equiv.prodAssoc ..).symm
variable {p}
public def whereAt (x:t.Deck p):t.Pos :=
  (x.1.1,(x.2 j).1)
public def cargo (x:t.Deck p):t.Pos :=
  (x.2 j).swap
public def put {R:Type} [Semiring R] (X:Matrix (t.Slot p) (t.Slot p) R) :
    Matrix (t.Deck p) (t.Deck p) R :=
  (X ⊗ₖ (1:Matrix (t.Rest L) (t.Rest L) R)).submatrix (t.layer p j) (t.layer p j)
public def spin (t:Tiles) (p:Pace L) (j:Rep L) (R:Type) [Semiring R] :
    Matrix (t.Deck p) (t.Deck p) R :=
  t.put j (t.swapMat p R)
section
variable {R S:Type} [CommSemiring R]
theorem put_apply (X:Matrix (t.Slot p) (t.Slot p) R) (x y) :
    t.put j X x y =
      if (t.layer p j x).2 = (t.layer p j y).2 then X (t.layer p j x).1 (t.layer p j y).1 else 0:= by
  simp [put,Matrix.one_apply]
theorem put_map [CommSemiring S] (X:Matrix (t.Slot p) (t.Slot p) R) (f:R →+* S) :
    (t.put j X).map f = t.put j (X.map f) :=
  Matrix.ext fun x y ↦ by simp [put_apply,apply_ite f]
theorem spin_map [CommSemiring S] (f:R →+* S) :
    (t.spin p j R).map f = t.spin p j S:= by
  have h:(t.swapMat p R).map f = t.swapMat p S :=
    Matrix.ext fun x y ↦ by simp [swapMat_apply,apply_ite f]
  rw [spin,put_map,h,spin]
theorem spin_spin:t.spin p j R * t.spin p j R = 1:= by
  have h:t.swapMat p R * t.swapMat p R = 1:= by
    refine Matrix.ext fun x y ↦ ?_
    have he:t.swap p (t.swap p y) = y:= rfl
    simp [Matrix.mul_apply,swapMat_apply,Matrix.one_apply,he]
  rw [spin,put,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,h,Matrix.one_mul,
      Matrix.one_kronecker_one]
  exact Matrix.submatrix_one _ (t.layer p j).injective
theorem still (X:Matrix (t.Slot p) (t.Slot p) R) {i:Rep L} (h:i ≠ j) :
    Routed (fun x y ↦ t.cargo i x = t.cargo i y) (t.put j X):= by
  obtain ⟨k,rfl⟩:= Fin.exists_succAbove_eq (n:= spare L) h
  intro x y hxy
  rw [put_apply] at hxy
  split at hxy
  · rename_i he
    exact congrArg Prod.swap (congrFun he k)
  contradiction
theorem turns :
    Routed (fun x y ↦ t.whereAt j x = t.cargo j y ∧ t.cargo j x = t.whereAt j y)
      (t.spin p j R):= by
  intro x y hxy
  rw [spin,put_apply,swapMat_apply] at hxy
  split_ifs at hxy <;> try contradiction
  rename_i he
  exact ⟨congrArg t.pos he,congrArg (fun z ↦ z.2.swap) he⟩
end
section
variable {R:Type} [SeminormedCommRing R] [NormOneClass R]
theorem norm_put (X:Matrix (t.Slot p) (t.Slot p) R) :
    ‖t.put j X‖ ≤ ‖X‖:= by
  rw [put,Matrix.opNorm_submatrix_equiv]
  exact (Matrix.opNorm_kronecker_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) Matrix.opNorm_one_le)
theorem norm_spin:‖t.spin p j R‖ ≤ 1 :=
  (t.norm_put ..).trans
    ((Matrix.opNorm_submatrix_le _ _ (t.swap p).injective).trans Matrix.opNorm_one_le)
end
variable (X:Matrix (t.Slot p) (t.Slot p) ℂ)
public def loss:Matrix (t.Deck p) (t.Deck p) ℂ :=
  1 - t.spin p j ℂ * t.put j X
theorem loss_still {i:Rep L} (h:i ≠ j) :
    Routed (fun x y ↦ t.cargo i x = t.cargo i y) (t.loss j X):= by
  rw [loss,sub_eq_add_neg,← neg_one_smul ℂ]
  exact Routed.add (Routed.one fun _ ↦ rfl)
    (((t.still j _ h).mul (t.still j _ h) (fun _ _ _ ↦ Eq.trans)).smul _)
theorem norm_loss :
    ‖t.loss j X‖ ≤ ‖X - t.swapMat p ℂ‖:= by
  have h:t.spin p j ℂ - t.put j X = t.put j (t.swapMat p ℂ - X):= by
    refine Matrix.ext fun x y ↦ ?_
    rw [Matrix.sub_apply,spin,put_apply,put_apply,put_apply]
    split <;> simp
  rw [loss,← t.spin_spin (p:= p) j,← Matrix.mul_sub,h]
  exact (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_spin j)).trans
      ((t.norm_put ..).trans_eq (norm_sub_rev ..)))
variable (Q:Matrix (t.Deck p) (t.Deck p) ℂ)
public def remnant:Fin (copies L + 1)→ Matrix (t.Deck p) (t.Deck p) ℂ :=
  Fin.induction Q (fun i F ↦ F * t.loss i X)
public def post:Matrix (t.Deck p) (t.Deck p) ℂ :=
  t.spin p j ℂ * t.remnant X Q j.castSucc * t.spin p j ℂ
public def earned:Matrix (t.Deck p) (t.Deck p) ℂ :=
  t.spin p j ℂ * (t.post j X Q * t.put j X)
theorem remnant_zero:t.remnant X Q 0 = Q:= Fin.induction_zero ..
theorem remnant_succ :
    t.remnant X Q j.succ = t.remnant X Q j.castSucc * t.loss j X :=
  Fin.induction_succ ..
theorem earned_eq :
    t.earned j X Q = t.remnant X Q j.castSucc - t.remnant X Q j.succ:= by
  rw [remnant_succ,loss,Matrix.mul_sub,Matrix.mul_one,sub_sub_cancel,
    earned,post]
  simp only [← Matrix.mul_assoc,spin_spin,Matrix.one_mul]
theorem telescope :
    ∑ j,t.earned j X Q = Q - t.remnant X Q (Fin.last _):= by
  have e:= (Fin.sum_univ_castSucc (t.remnant X Q)).symm.trans (Fin.sum_univ_succ _)
  rw [remnant_zero] at e
  simp only [earned_eq,Finset.sum_sub_distrib]
  rw [sub_eq_sub_iff_add_eq_add]
  exact e
theorem post_route (r:t.Pos→ t.Pos→ Prop)
    (h:Routed (fun x y ↦ r (t.cargo j x) (t.cargo j y)) Q) :
    Routed (fun x y ↦ r (t.whereAt j x) (t.whereAt j y)) (t.post j X Q):= by
  have hr (k) (hk:k ≤ j.castSucc) :
      Routed (fun x y ↦ r (t.cargo j x) (t.cargo j y)) (t.remnant X Q k):= by
    induction k using Fin.induction with
    | zero => rw [remnant_zero]; exact h
    | succ i ih =>
      have hij:i < j:= hk
      rw [remnant_succ]
      exact (ih hij.le).mul (t.loss_still _ X hij.ne') (fun _ _ _ h₁ h₂ ↦ h₂ ▸ h₁)
  have hl:Routed (fun x y ↦ r (t.whereAt j x) (t.cargo j y))
      (t.spin p j ℂ * t.remnant X Q j.castSucc) :=
    (t.turns j).mul (hr _ le_rfl) (fun _ _ _ h₁ h₂ ↦ h₁.1 ▸ h₂)
  exact hl.mul (t.turns j) (fun _ _ _ h₁ h₂ ↦ h₂.2 ▸ h₁)
section
variable {X Q}
theorem norm_remnant {ε:ℝ} (hX:‖X - t.swapMat p ℂ‖ ≤ ε) (hQ:‖Q‖ ≤ 1)
    (k:Fin (copies L + 1)) :
    ‖t.remnant X Q k‖ ≤ ε ^ k.val:= by
  induction k using Fin.induction with
  | zero => rw [remnant_zero,Fin.val_zero,pow_zero]; exact hQ
  | succ i ih =>
    rw [remnant_succ,Fin.val_succ,pow_succ]
    exact (Matrix.linfty_opNorm_mul ..).trans
      (mul_le_mul ih ((t.norm_loss ..).trans hX) (norm_nonneg _) ((norm_nonneg _).trans ih))
theorem norm_post (hX:‖X - t.swapMat p ℂ‖ ≤ 1) (hQ:‖Q‖ ≤ 1) :
    ‖t.post j X Q‖ ≤ 1 :=
  (Matrix.linfty_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ((Matrix.linfty_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_spin j)).trans ((t.norm_remnant hX hQ _).trans_eq (one_pow _))))).trans (t.norm_spin j))
end
variable (u:t.Start→ t.P) (f:t.Head p × t.Head p)
public def unitMat:Matrix (t.Head p) (t.Head p) ℂ:= Matrix.single f.2 f.1 1
public def order:Matrix (t.Deck p) (t.Deck p) ℂ:= t.unitMat f ⊗ₖ t.motion L u
theorem norm_unitMat:‖t.unitMat f‖ ≤ 1:= by
  rw [Matrix.opNorm_le_iff zero_le_one]
  intro i
  by_cases h:f.2 = i
  · simp [unitMat,Matrix.single,h,apply_ite (‖·‖)]
  · simp [unitMat,Matrix.single,h]
variable {u} in
theorem norm_order (h:t.Scored u):‖t.order u f‖ ≤ 1 :=
  (Matrix.opNorm_kronecker_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_unitMat _)).trans h.norm_motion)
theorem post_ride :
    Routed (fun x y ↦ t.Ride u (t.whereAt j x) (t.whereAt j y))
      (t.post j X (t.order u f)):= by
  apply post_route
  intro x y h
  exact t.route_motion u j (right_ne_zero_of_mul h)
end Tiles
end OAT.CurvePeriods.Bridge
end
end
end

-- CurvePeriods.Bridge.Weyl
section
section
noncomputable section
namespace OAT.CurvePeriods.Clock
open PolyAction MvPolynomial
open scoped Matrix
variable {I C Y:Type} {R S:Type*} {A B:Clock I C Y} {q:I→ ℕ}
open Classical in
public def weyl (R:Type*) [CommSemiring R] (a:A.Idx) (b:B.Idx) :
    Matrix B.Idx A.Idx R :=
  Matrix.of fun d e ↦ if e.val + b.val = d.val + a.val then e.val.choose a.val else 0
public structure WeylOK (q:I→ ℕ) (a:A.Idx) (b:B.Idx):Prop where
  rise:RiseRel b a
  bound i c:flag i c a.val ≤ q i
section
variable [CommSemiring R]
theorem weyl_apply (a:A.Idx) (b:B.Idx) (d:B.Idx) (e:A.Idx)
    [Decidable (e.val + b.val = d.val + a.val)] :
    weyl R a b d e =
      if e.val + b.val = d.val + a.val then (e.val.choose a.val:R) else 0:= by
  simp [weyl]
theorem weyl_map [CommSemiring S] (a:A.Idx) (b:B.Idx) (f:R →+* S) :
    (weyl R a b).map f = weyl S a b:= by
  classical
  exact Matrix.ext fun d e ↦ by simp [weyl_apply,apply_ite f]
variable {a:A.Idx} {b:B.Idx}
theorem of_weyl_ne {d:B.Idx} {e:A.Idx} (hne:weyl R a b d e ≠ 0) :
    ∃ m,e.val = a.val + m ∧ d.val = b.val + m:= by
  classical
  rw [weyl_apply] at hne
  split at hne
  · rename_i he
    have hle:a.val ≤ e.val:= by
      by_contra h
      rw [Finsupp.choose_eq_zero_iff.mpr h,Nat.cast_zero] at hne
      contradiction
    obtain ⟨m,hm⟩:= exists_add_of_le hle
    refine ⟨m,hm,add_right_cancel (b:= a.val) ?_⟩
    rw [← he,hm]
    ac_rfl
  · contradiction
theorem weyl_rise (hr:RiseRel b a):Routed RiseRel (weyl R a b):= by
  intro d e hne
  obtain ⟨m,he,hd⟩:= of_weyl_ne hne
  rw [RiseRel,hd,he,RiseOK.add_iff]
  exact hr
theorem weyl_drop (h:WeylOK q a b):Routed (DropRel q) (weyl R a b):= by
  intro d e hne
  obtain ⟨m,he,hd⟩:= of_weyl_ne hne
  intro i c
  rw [hd,he,map_add,map_add]
  have:= h.bound i c
  omega
end
variable [Fintype I] [Fintype C] [Fintype Y]
section
variable [CommSemiring R]
public def probe (u:Alphabet I C Y→ R) (F:Matrix B.Idx A.Idx R) (e:A.Idx):R :=
  (B.shift u * F) 0 e
theorem probe_poly (F:Matrix B.Idx A.Idx R) (e:A.Idx) :
    probe X (F.map MvPolynomial.C) e = ∑ d,monomial d.val (F d e):= by
  rw [probe,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [shift_zero_row,monoEval_X,Matrix.map_apply,mul_comm,C_mul_monomial,mul_one]
theorem coeff_probe (F:Matrix B.Idx A.Idx R) (d:B.Idx) (e:A.Idx) :
    coeff d.val (probe X (F.map MvPolynomial.C) e) = F d e:= by
  classical
  rw [probe_poly]
  simp [coeff_sum,coeff_monomial,Idx.val_injective.eq_iff]
theorem probe_sum {ι:Type*} (u:Alphabet I C Y→ R)
    (s:Finset ι) (F:ι→ Matrix B.Idx A.Idx R) (e:A.Idx) :
    probe u (∑ i ∈ s,F i) e = ∑ i ∈ s,probe u (F i) e:= by
  simp only [probe,Matrix.mul_sum,Matrix.sum_apply]
theorem probe_smul (u:Alphabet I C Y→ R)
    (c:R) (F:Matrix B.Idx A.Idx R) (e:A.Idx) :
    probe u (c • F) e = c * probe u F e:= by
  rw [probe,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,probe]
theorem probe_weyl (u:Alphabet I C Y→ R) {a:A.Idx} {b:B.Idx}
    (hr:RiseRel b a) (e:A.Idx) :
    probe u (weyl R a b) e = monoEval b.val u * A.shift u a e:= by
  classical
  rw [probe,Matrix.mul_apply]
  by_cases hle:a.val ≤ e.val
  · have r:RiseOK B A (b.val + (e.val - a.val)) e.val:= by
      simpa only [add_tsub_cancel_of_le hle] using
        (RiseOK.add_iff (f:= e.val - a.val)).mpr hr
    let d:B.Idx:= ⟨_,r.allows e.mem⟩
    have he:e.val + b.val = d.val + a.val:= by
      change _ = b.val + (e.val - a.val) + a.val
      rw [add_assoc,tsub_add_cancel_of_le hle,add_comm]
    rw [Finset.sum_eq_single d]
    · rw [shift_zero_row,weyl_apply,if_pos he,shift_apply,
        show d.val = b.val + (e.val - a.val) from rfl,monoEval_add]
      ac_rfl
    · intro d' _ hne
      have hn:e.val + b.val ≠ d'.val + a.val :=
        fun he' ↦ hne (Idx.val_injective (add_right_cancel (he'.symm.trans he)))
      rw [weyl_apply,if_neg hn,mul_zero]
    · simp
  · rw [shift_eq_zero _ _ hle,mul_zero]
    apply Finset.sum_eq_zero
    intro d _
    rw [weyl_apply,Finsupp.choose_eq_zero_iff.mpr hle,Nat.cast_zero,ite_self,mul_zero]
end
section
variable [CommRing R] {a:A.Idx} {b:B.Idx}
theorem probe_center_weyl (u v:Alphabet I C Y→ R)
    (hr:RiseRel b a) (e:A.Idx) :
    probe u (center v (weyl R a b)) e = monoEval b.val (u + v) * A.shift u a e:= by
  rw [probe,center,← Matrix.mul_assoc,← Matrix.mul_assoc,shift_mul,Matrix.mul_apply]
  calc
    _ = ∑ c,(monoEval b.val (u + v) * A.shift (u + v) a c) * A.shift (-v) c e :=
      Finset.sum_congr rfl fun c _ ↦ congrArg (· * _) (probe_weyl _ hr c)
    _ = _:= by
      simp only [mul_assoc,← Finset.mul_sum,← Matrix.mul_apply,shift_mul,add_neg_cancel_right]
theorem filtered_weyl (h:WeylOK q a b):Filtered q (weyl R a b) where
  rise:= weyl_rise h.rise
  drop v:= by
    intro d e hne
    change center v _ d e ≠ 0 at hne
    rw [← coeff_probe (center _ _) d e,center_map,weyl_map,probe_center_weyl _ _ h.rise] at hne
    by_cases hle:a.val ≤ e.val
    · rw [shift_apply,monoEval_X,← mul_assoc,← mem_support_iff] at hne
      obtain ⟨c,-,f,hf,hd⟩:= mem_support_mul hne
      rw [eq_of_mem_support_monomial hf] at hd
      have he:= tsub_add_cancel_of_le hle
      generalize e.val - a.val = m at hd he
      intro i z
      rw [← hd,← he,map_add,map_add]
      have:= h.bound i z
      omega
    · rw [shift_eq_zero _ _ hle,mul_zero,coeff_zero_apply] at hne
      contradiction
variable {F:Matrix B.Idx A.Idx R}
theorem probe_symbol (F:Matrix B.Idx A.Idx R) (e:A.Idx) :
    probe X (F.map MvPolynomial.C) e = ∑ a,symbol F 0 a * A.shift X a e:= by
  rw [← Matrix.mul_apply,symbol,center_mul_shift,probe]
theorem symbol_zero_row (F:Matrix B.Idx A.Idx R) (a:A.Idx) :
    symbol F 0 a =
    ∑ c:A.Idx,∑ d:B.Idx,monomial d.val (F d c) * A.shift (-X) c a:= by
  rw [symbol,center,Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun c _ ↦ by rw [← Finset.sum_mul,← probe_poly,probe])
theorem shift_neg_X (A:Clock I C Y) (c a:A.Idx) :
    A.shift (-X) c a =
      monomial (a.val - c.val) (A.shift (fun _ ↦ (-1:R)) c a):= by
  let v:Alphabet I C Y→ R:= fun _ ↦ -1
  have he:-X = (MvPolynomial.C ∘ v) * X:= funext fun x ↦ by simp [v]
  rw [he,shift_apply,monoEval_mul,monoEval_X,Function.comp_def,
    ← map_monoEval,C_mul_monomial,mul_one,
    ← map_natCast MvPolynomial.C,C_mul_monomial,shift_apply]
theorem symbol_support_rise (h:Routed RiseRel F) {a:A.Idx} {e:Mon I C Y}
    (he:e ∈ (symbol F 0 a).support):RiseOK B A e a.val:= by
  rw [symbol_zero_row] at he
  obtain ⟨c,-,he⟩:= mem_support_sum he
  obtain ⟨d,-,he⟩:= mem_support_sum he
  have hF:F d c ≠ 0:= by
    intro hn
    rw [hn,map_zero,zero_mul] at he
    simp at he
  have hle:c.val ≤ a.val:= by
    by_contra hn
    rw [shift_eq_zero _ _ hn,mul_zero] at he
    simp at he
  rw [shift_neg_X,monomial_mul] at he
  rw [eq_of_mem_support_monomial he]
  simpa only [add_tsub_cancel_of_le hle] using
    (RiseOK.add_iff (f:= a.val - c.val)).mpr (h hF)
public def weylCoeff (F:Matrix B.Idx A.Idx R) (a:A.Idx) (b:B.Idx):R :=
  coeff b.val (symbol F 0 a)
theorem symbol_weylCoeff (h:Routed RiseRel F) (a:A.Idx) :
    symbol F 0 a = ∑ b:B.Idx,monomial b.val (weylCoeff F a b) :=
  (sum_monomial_coeff_on Idx.val Idx.val_injective _
    (fun _ he ↦ ⟨⟨_,(symbol_support_rise h he).allows a.mem⟩,rfl⟩)).symm
theorem rise_of_weylCoeff (h:Routed RiseRel F) (hne:weylCoeff F a b ≠ 0) :
    RiseRel b a :=
  symbol_support_rise h (mem_support_iff.mpr hne)
theorem Filtered.ok [Infinite R] [IsDomain R] (h:Filtered q F) (hne:weylCoeff F a b ≠ 0) :
    WeylOK q a b where
  rise:= rise_of_weylCoeff h.rise hne
  bound i c:= by
    have hs:symbol F 0 a ≠ 0:= by
      intro hz
      exact hne (by rw [weylCoeff,hz,coeff_zero_apply])
    simpa using h.drop_symbol hs i c
theorem mapMat_smul {m n:Type*} [CommRing S] (f:R →+* S) (r:R) (M:Matrix m n R) :
    (r • M).map f = f r • M.map f :=
  Matrix.ext fun i j ↦ map_mul f r (M i j)
private theorem probe_term (h:Routed RiseRel F) (a:A.Idx) (b:B.Idx) (e:A.Idx) :
    probe X ((weylCoeff F a b • weyl R a b).map MvPolynomial.C) e =
      monomial b.val (weylCoeff F a b) * A.shift X a e:= by
  by_cases hz:weylCoeff F a b = 0
  · rw [hz,zero_smul,Matrix.map_zero _ (map_zero _),probe,Matrix.mul_zero,
      Matrix.zero_apply,map_zero,zero_mul]
  rw [mapMat_smul,probe_smul,weyl_map,probe_weyl _ (rise_of_weylCoeff h hz),
    monoEval_X,← mul_assoc,C_mul_monomial,mul_one]
theorem sum_weyl (h:Routed RiseRel F) :
    ∑ a,∑ b,weylCoeff F a b • weyl R a b = F:= by
  apply Matrix.ext
  intro d e
  refine (coeff_probe _ d e).symm.trans (Eq.trans ?_ (coeff_probe F d e))
  simp only [Bridge.mapMat_sum,probe_sum,probe_term h]
  rw [probe_symbol]
  simp only [symbol_weylCoeff h,Finset.sum_mul]
open Classical in
public def project (q:I→ ℕ) (F:Matrix B.Idx A.Idx R):Matrix B.Idx A.Idx R :=
  ∑ a,∑ b,if WeylOK q a b then weylCoeff F a b • weyl R a b else 0
theorem filtered_project (q:I→ ℕ) (F:Matrix B.Idx A.Idx R):Filtered q (project q F):= by
  unfold project
  refine .sum fun a _ ↦ .sum fun b _ ↦ ?_
  split
  · rename_i h
    exact (filtered_weyl h).smul _
  · exact .zero
theorem Filtered.project_eq [Infinite R] [IsDomain R] (h:Filtered q F) :
    project q F = F:= by
  refine Eq.trans ?_ (sum_weyl h.rise)
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rfl
  · rename_i hn
    rw [not_ne_iff.mp (mt h.ok hn),zero_smul]
theorem symbol_map [CommRing S] (F:Matrix B.Idx A.Idx R) (f:R →+* S) :
    symbol (F.map f) = (symbol F).map (map f):= by
  rw [symbol,symbol,center_map,show map f ∘ X = (X:Alphabet I C Y→ _) from
    funext fun _ ↦ map_X _ _]
  exact congrArg (center X) (Matrix.ext fun i j ↦ (map_C f (F i j)).symm)
theorem weylCoeff_map [CommRing S] (F:Matrix B.Idx A.Idx R)
    (f:R →+* S) (a:A.Idx) (b:B.Idx) :
    weylCoeff (F.map f) a b = f (weylCoeff F a b):= by
  rw [weylCoeff,symbol_map,Matrix.map_apply,coeff_map_apply,weylCoeff]
theorem project_map [CommRing S] (q:I→ ℕ) (F:Matrix B.Idx A.Idx R) (f:R →+* S) :
    project q (F.map f) = (project q F).map f:= by
  simp only [project,weylCoeff_map,Bridge.mapMat_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rw [mapMat_smul,weyl_map]
  · rw [Matrix.map_zero _ (map_zero _)]
theorem symbol_sub (F G:Matrix B.Idx A.Idx R) :
    symbol (F - G) = symbol F - symbol G:= by
  simp only [symbol,center,Matrix.map_sub _ (map_sub _),Matrix.mul_sub,Matrix.sub_mul]
theorem weylCoeff_sub (F G:Matrix B.Idx A.Idx R) (a:A.Idx) (b:B.Idx) :
    weylCoeff (F - G) a b = weylCoeff F a b - weylCoeff G a b:= by
  simp only [weylCoeff,symbol_sub,Matrix.sub_apply,coeff_sub]
theorem project_sub (q:I→ ℕ) (F G:Matrix B.Idx A.Idx R) :
    project q (F - G) = project q F - project q G:= by
  simp only [project,weylCoeff_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rw [sub_smul]
  · rw [sub_zero]
end
open scoped Matrix.Norms.Operator OAT.MvPolynomialNorm
public def overhead (A:Clock I C Y):ℝ:= Fintype.card A.Idx * 2 ^ A.order
theorem overhead_nonneg (A:Clock I C Y):0 ≤ A.overhead:= by
  unfold overhead
  positivity
variable [SeminormedCommRing R] [NormOneClass R]
theorem norm_shift_le_overhead (A:Clock I C Y)
    {u:Alphabet I C Y→ R} (hu:∀ x,‖u x‖ ≤ 1) :
    ‖A.shift u‖ ≤ A.overhead:= by
  rw [overhead,← one_add_one_eq_two]
  exact norm_shift_le _ zero_le_one hu
theorem norm_weyl (a:A.Idx) (b:B.Idx):‖weyl R a b‖ ≤ A.overhead:= by
  classical
  refine Matrix.opNorm_le_card (by positivity) fun d e ↦ ?_
  rw [weyl_apply]
  split
  · rw [← nsmul_one]
    refine norm_nsmul_le.trans ?_
    rw [norm_one,mul_one]
    exact_mod_cast (Finsupp.choose_le_two_pow ..).trans
      (Nat.pow_le_pow_right (by decide) e.degree_le)
  · rw [norm_zero]; positivity
theorem norm_symbol (F:Matrix B.Idx A.Idx R) :
    ‖symbol F‖ ≤ B.overhead * ‖F‖ * A.overhead:= by
  have h:‖F.map (MvPolynomial.C (σ:= Alphabet I C Y))‖ ≤ ‖F‖ :=
    Matrix.opNorm_map_le _ _ fun _ ↦ by simp
  exact (Matrix.linfty_opNorm_mul ..).trans
    (mul_le_mul
      ((Matrix.linfty_opNorm_mul ..).trans
        (mul_le_mul (norm_shift_le_overhead _ (by simp)) h
          (norm_nonneg _) (overhead_nonneg _)))
      (norm_shift_le_overhead _ (by simp)) (norm_nonneg _)
      (mul_nonneg (overhead_nonneg _) (norm_nonneg _)))
theorem norm_weylCoeff (F:Matrix B.Idx A.Idx R) (a:A.Idx) (b:B.Idx) :
    ‖weylCoeff F a b‖ ≤ B.overhead * ‖F‖ * A.overhead :=
  (norm_coeff_le ..).trans (((symbol F).entry_le_opNorm ..).trans (norm_symbol F))
public def projectCost (A B:Clock I C Y):ℝ :=
  Fintype.card A.Idx * (Fintype.card B.Idx * (B.overhead * A.overhead * A.overhead))
theorem projectCost_nonneg (A B:Clock I C Y):0 ≤ projectCost A B:= by
  unfold projectCost overhead
  positivity
theorem norm_project (q:I→ ℕ) (F:Matrix B.Idx A.Idx R) :
    ‖project q F‖ ≤ projectCost A B * ‖F‖:= by
  rw [projectCost,mul_assoc,mul_assoc (Fintype.card B.Idx:ℝ),
    show B.overhead * A.overhead * A.overhead * ‖F‖ =
      B.overhead * ‖F‖ * A.overhead * A.overhead by ac_rfl]
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro a _
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro b _
  split
  · exact (norm_smul_le ..).trans (mul_le_mul (norm_weylCoeff F a b)
      (norm_weyl a b) (norm_nonneg _) (by unfold overhead; positivity))
  · rw [norm_zero]; unfold overhead; positivity
open Seed
theorem shift_prod {P:Type} [CommSemiring P] (u:Alphabet I C Y→ P)
    (d e:A.Idx) :
    A.shift u d e = ∏ x,pascal (u x) (d.val x) (e.val x):= by
  classical
  rw [shift_eq,aff_apply,coeff_monoEval_affine_shift_prod]
  rfl
theorem weyl_shift_apply {P:Type} [CommSemiring P] (a:A.Idx) (b:B.Idx)
    (u:Alphabet I C Y→ P) (d:B.Idx) (e:A.Idx) :
    (weyl P a b * A.shift u) d e =
      ∏ x,op (u x) (a.val x) (b.val x) (d.val x) (e.val x):= by
  classical
  rw [Matrix.mul_apply]
  by_cases hle:b.val ≤ d.val
  · let m:= d.val - b.val + a.val
    have hm:m + b.val = d.val + a.val:= by
      rw [show m = d.val - b.val + a.val from rfl,add_right_comm,tsub_add_cancel_of_le hle]
    have hw (f:A.Idx):weyl P a b d f =
        if f.val = m then (f.val.choose a.val:P) else 0:= by
      simp only [weyl_apply,← hm,add_left_inj]
    have hop (x):op (u x) (a.val x) (b.val x) (d.val x) (e.val x) =
        ((m x).choose (a.val x):P) * pascal (u x) (m x) (e.val x):= by
      rw [op,if_pos (hle x)]
      simp [m]
    simp only [hop]
    by_cases hin:A.Allows m
    · rw [Finset.sum_eq_single (⟨m,hin⟩:A.Idx)]
      · rw [hw,if_pos rfl,shift_prod,Finsupp.choose_fintype,Nat.cast_prod,
          Finset.prod_mul_distrib]
      · intro f _ hf
        rw [hw,if_neg (fun he ↦ hf (Idx.val_injective he)),zero_mul]
      · simp
    · rw [Finset.sum_eq_zero]
      · obtain ⟨x,hx⟩:= not_forall.mp (mt e.mem.mono hin)
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
        rw [pascal,Nat.choose_eq_zero_of_lt (lt_of_not_ge hx),Nat.cast_zero,zero_mul,mul_zero]
      intro f _
      have hne:f.val ≠ m:= fun he ↦ hin (he ▸ f.mem)
      rw [hw,if_neg hne,zero_mul]
  · rw [Finset.sum_eq_zero]
    · obtain ⟨x,hx⟩:= not_forall.mp hle
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [op,if_neg hx]
    intro f _
    rw [show weyl P a b d f = 0 from by
      by_contra hn
      obtain ⟨m,-,he⟩:= of_weyl_ne hn
      exact hle (he ▸ le_self_add),zero_mul]
end OAT.CurvePeriods.Clock
end
end
end

-- CurvePeriods.Bridge.Joint
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Pace Seed Clock Filter MvPolynomial
variable {L:ℕ}
section
variable (p:Pace L) (Y:Type)
public abbrev K₀:= (aMask p Y).Idx
public abbrev K₁:= (cMask p Y).Idx
public abbrev Alpha (L:ℕ) (Y:Type):= Alphabet (Samples L) (Cells L) Y
public abbrev S₀:= (scalarShape p 0).A
public abbrev S₁:= (scalarShape p 0).C
public abbrev Key (s:ℕ):= (scalarShape p s).B
public abbrev Env [Fintype Y]:= (i:Samples L)→ Simplex Y ((cMask p Y).total i)
end
variable {p:Pace L} {Y:Type}
public def s₀ (k:K₀ p Y):S₀ p :=
  fun c i ↦ ⟨_,(k.scalar_le i c).trans_lt (Nat.sub_lt (p.D_pos i) Nat.one_pos)⟩
public def s₁ (k:K₁ p Y):S₁ p :=
  fun c i ↦ ⟨_,(k.scalar_le i c).trans_lt (Nat.sub_lt (Dplus_pos p i) Nat.one_pos)⟩
section
variable [Fintype Y]
theorem slow_le {A:StageClock L Y} (k:A.Idx) (i) :
    ∑ y,k.val (.inr y,i) ≤ A.total i:= by
  have h:= k.total_le i
  rw [totalGrade_eq_sum,Fintype.sum_sum_type] at h
  exact (Nat.le_add_left ..).trans h
public def y₀ (k:K₀ p Y):Env p Y :=
  fun i ↦ ⟨_,(slow_le k i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩
public def y₁ (k:K₁ p Y):Env p Y :=
  fun i ↦ ⟨_,slow_le k i⟩
theorem card_K₀ (p:Pace L) (Y:Type) [Fintype Y] :
    Fintype.card (K₀ p Y) ≤ Fintype.card (S₀ p × Env p Y):= by
  apply Fintype.card_le_of_injective (fun k ↦ (s₀ k,y₀ k))
  intro k k' h
  apply Idx.ext
  apply Finsupp.ext
  rintro ⟨c | y,i⟩
  · exact congrArg (fun z ↦ (z.1 c i).val) h
  · exact congrArg (fun z ↦ (z.2 i).val y) h
theorem card_K₁ (p:Pace L) (Y:Type) [Fintype Y] :
    Fintype.card (K₁ p Y) ≤ Fintype.card (S₁ p × Env p Y):= by
  apply Fintype.card_le_of_injective (fun k ↦ (s₁ k,y₁ k))
  intro k k' h
  apply Idx.ext
  apply Finsupp.ext
  rintro ⟨c | y,i⟩
  · exact congrArg (fun z ↦ (z.1 c i).val) h
  · exact congrArg (fun z ↦ (z.2 i).val y) h
public def pack (x:Cells L→ Samples L→ ℕ) (y:Samples L→ Y→ ℕ):Alpha L Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | (.inl c,i) => x c i
    | (.inr j,i) => y i j
theorem pack_total (x:Cells L→ Samples L→ ℕ) (y:Samples L→ Y→ ℕ) (i) :
    totalGrade i (pack x y) = (∑ c,x c i) + ∑ j,y i j:= by
  rw [totalGrade_eq_sum,Fintype.sum_sum_type]; rfl
@[simp] theorem pack_inl (x:Cells L→ Samples L→ ℕ) (y:Samples L→ Y→ ℕ) (c i) :
    pack x y (.inl c,i) = x c i:= rfl
@[simp] theorem pack_inr (x:Cells L→ Samples L→ ℕ) (y:Samples L→ Y→ ℕ) (j i) :
    pack x y (.inr j,i) = y i j:= rfl
public def pack₀ (x:S₀ p) (y:SlowMono p Y):K₀ p Y where
  val:= pack (fun c i ↦ x c i) (fun i ↦ (y i).val)
  mem:= by
    rintro i (_|c)
    · rw [grade_none,pack_total,add_comm]
      apply Nat.add_le_add (y i).bound
      simpa [Cells] using Finset.sum_le_sum (fun c (_:c ∈ Finset.univ) ↦ (x c i).isLt.le)
    · exact Nat.le_sub_one_of_lt (x c i).isLt
public def pack₁ (x:S₁ p) (y:SlowMono p Y):K₁ p Y where
  val:= pack (fun c i ↦ x c i) (fun i ↦ (y i).val)
  mem:= by
    rintro i (_|c)
    · rw [grade_none,pack_total,add_comm]
      apply Nat.add_le_add (y i).bound
      have h:Dplus p i ≤ 3 * p.D i :=
        (Dplus_le p i).trans (Nat.mul_le_mul_right _ (by decide))
      rw [mul_comm 3,mul_assoc]
      simpa [Cells] using Finset.sum_le_sum fun c (_:c ∈ Finset.univ) ↦ (x c i).isLt.le.trans h
    · exact Nat.le_sub_one_of_lt (x c i).isLt
end
public abbrev Offsets (L s:ℕ):= Cells L→ Offset L s
variable {n:Type} {s:ℕ}
public def offsets (o:Key p s):Offsets L s:= fun c ↦ (o c).1
public def jump (e:n ↪ Lane L) (ω:Offsets L s):Jump L s n:= fun c j ↦ ω c (e j)
variable [Fintype n]
section
variable (e:n ↪ Lane L)
public def slip {R:Type} [CommRing R] (ω:Offsets L s):Alpha L Y→ MvPolynomial (Vars L) R
  | (.inl c,i) => ∑ l ∈ (Finset.univ.map e)ᶜ,((ω c l).val:MvPolynomial _ R) * X (l,i)
  | (.inr _,_) => 0
theorem map_slip {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (ω:Offsets L s) :
    MvPolynomial.map f ∘ slip (Y:= Y) e ω = slip e ω:= by
  funext x; rcases x with ⟨c|y,i⟩ <;> simp [slip]
variable (T:Matrix n n ℂ)
public def jog (ω:Offsets L s):Alpha L Y→ Poly L :=
  slip e ω + vector e T (jump e ω)
set_option maxHeartbeats 1600000 in
theorem jog_inl (ω:Offsets L s) (c i) :
    jog (Y:= Y) e T ω (.inl c,i) = step (pump e (fun _ ↦ T) ∘ X) (ω c) i:= by
  rw [jog,Pi.add_apply,add_comm,slip,vector,step,sum_eq_block_add_off e]
  simp only [Function.comp_apply,pump_X]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [pump_X_off _ _ (by simpa [Set.mem_range] using hl)]
theorem jog_inr (ω:Offsets L s) (y:Y) (i) :
    jog e T ω (.inr y,i) = 0:= zero_add _
theorem replace_jump (ω:Offsets L s) (z:Jump L (s+1) n) :
    ∃ ω':Offsets L (s+1),slip e ω + vector (Y:= Y) e T z = jog e T ω':= by
  let off:Offsets L (s+1):= fun c l ↦ ⟨(ω c l).val,by
    have h:(K L s:ℤ) ≤ K L (s+1):= by exact_mod_cast K_mono L (Nat.le_succ s)
    exact ⟨(neg_le_neg h).trans (ω c l).property.1,(ω c l).property.2.trans h⟩⟩
  let ω':Offsets L (s+1):= fun c ↦ Function.extend e (z c) (off c)
  have hj:jump e ω' = z:= by funext c j; exact e.injective.extend_apply ..
  refine ⟨ω',?_⟩
  rw [jog,hj,add_left_inj]
  funext x
  rcases x with ⟨c|y,i⟩
  · rw [slip,slip]
    apply Finset.sum_congr rfl
    intro l hl
    have he:ω' c l = off c l:= Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hl)
    rw [he]
  · rfl
end
public def fee (p:Pace L) (s:ℕ) (i:Samples L):ℕ :=
  growth p s i + slowGrowth p i
public structure Room (p:Pace L) (s:ℕ):Prop where
  scalar (i):growth p s i < p.D i
  slow (i):slowGrowth p i ≤ p.D i
  next:fee p s + added p ≤ growth p (s+1)
theorem eventually_room :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,∀ s < depth L,Room p s:= by
  have hcost:Tendsto (fun L ↦ (lam L)^3 * (m L:ℝ)^100 + (lam L)^2)
      atTop (nhds 0):= by
    simp only [pow_succ _ 2,mul_assoc (lam _ ^ 2)]
    simpa using (((tendsto_lam.pow 2).mul (lam_small 100)).add (tendsto_lam.pow 2))
  filter_upwards [eventually_growth,tendsto_lam.eventually (gt_mem_nhds (by norm_num:(0:ℝ) < 1/2)),
    hcost.eventually (ge_mem_nhds zero_lt_one)] with L hg hl hc
  filter_upwards [hg,rounded L] with p hg hr s hs
  have hd (t) (ht:t ≤ depth L) (i):growth p t i < p.D i:= by
    refine (hg t ht i).trans_lt ?_
    rw [← Nat.cast_lt (α:= ℝ),Nat.cast_mul,hr.extra_eq,← mul_assoc,Nat.cast_ofNat]
    exact mul_lt_of_lt_one_left (by exact_mod_cast p.D_pos i) (by linarith)
  have hn (i):growth p s i + slowGrowth p i + added p i ≤ growth p (s+1) i:= by
    have ha:(added p i:ℝ) ≤ lam L ^ 4 * p.D i :=
      Nat.floor_le (by positivity)
    rw [← Nat.cast_le (α:= ℝ),Nat.cast_add,Nat.cast_add,
      hr.growth_eq,hr.growth_eq,hr.slowGrowth_eq,slowLen]
    push_cast
    linarith only [ha,mul_le_mul_of_nonneg_right hc
      (by positivity:0 ≤ lam L ^ 2 * p.D i)]
  refine ⟨hd s hs.le,fun i ↦ ?_,hn⟩
  exact le_trans (le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))
    ((hn i).trans (hd (s+1) hs i).le)
variable [Fintype Y]
namespace Room
variable (h:Room p s) (o:Key p s) (d:SlowOps p Y)
public def diff (h:Room p s) (o:Key p s) (d:SlowOps p Y):K₀ p Y :=
  pack₀ (fun c i ↦ ⟨_,((o c).2 i).deriv_le.trans_lt (h.scalar i)⟩)
    (fun i ↦ ⟨_,(d i).1.bound.trans (slowGrowth_le ..)⟩)
public def mon (h:Room p s) (o:Key p s) (d:SlowOps p Y):K₁ p Y :=
  pack₁ (fun c i ↦ ⟨_,((o c).2 i).mul_le.trans_lt
    (Nat.add_lt_add_right (((o c).2 i).deriv_le.trans_lt (h.scalar i)) _)⟩)
    (fun i ↦ ⟨_,(d i).2.bound.trans (slowGrowth_le ..)⟩)
theorem ok:WeylOK (fee p s) (h.diff o d) (h.mon o d) where
  bound i c:= by
    rw [flag_eq_sum,fee]
    exact Nat.add_le_add ((o c).2 i).deriv_le (d i).1.bound
  rise:= by
    rintro i (_|c)
    · simp only [grade_none,diff,mon,pack₀,pack₁,pack_total,cap,aMask,cMask]
      have hs:∑ c,((o c).2 i).mul ≤ (∑ c,((o c).2 i).deriv) + m L * p.D i:= by
        have he c:= ((o c).2 i).mul_le.trans (Nat.add_le_add_left (extra_le ..) _)
        simpa [Cells,Finset.sum_add_distrib] using Finset.sum_le_sum
          (fun c (_:c ∈ Finset.univ) ↦ he c)
      have hy:∑ y,(d i).2.val y ≤ m L * p.D i :=
        (d i).2.bound.trans ((h.slow i).trans (Nat.le_mul_of_pos_left _ (m_pos L)))
      rw [mul_assoc 3]
      omega
    · change ((o c).2 i).mul + (p.D i - 1) ≤
        ((o c).2 i).deriv + (p.D i + extra p i - 1)
      have:= ((o c).2 i).mul_le
      have:= p.D_pos i
      omega
public def knee (h:Room p s) (o:Key p s) (d:SlowOps p Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  weyl _ (h.diff o d) (h.mon o d)
theorem filtered:Filtered (fee p s) (h.knee o d) :=
  filtered_weyl (h.ok o d)
end Room
variable (e:n ↪ Lane L) (T:Matrix n n ℂ)
public def raw (p:Pace L) (s:ℕ) (e:n ↪ Lane L) (T:Matrix n n ℂ) :=
  pump e (fun _ ↦ T) ∘ scalar p s
theorem raw_apply (i) :
    raw p s e T i = scalarAt p s (pump e (fun _ ↦ T) ∘ X) i :=
  map_scalarAt (pump e (fun _ ↦ T)).toRingHom p s X i
namespace Room
public def swing (h:Room p s) (e:n ↪ Lane L) (T:Matrix n n ℂ) (o:Key p s) (d:SlowOps p Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  h.knee o d * (aMask p Y).shift (jog e T (offsets o))
theorem high (h:Room p s) (o:Key p s) (d:SlowOps p Y) (a c y z) :
    h.swing e T o d (pack₁ c z) (pack₀ a y) = raw p s e T ((),a,o,c) * Seed.slow d z y:= by
  rw [swing,knee,weyl_shift_apply,Fintype.prod_prod_type,Fintype.prod_sum_type,raw_apply]
  simp only [jog_inl,jog_inr]
  exact congrArg (_ * ·) Finset.prod_comm
end Room
public def Covered (e:n ↪ Lane L) (T:Matrix n n ℂ) (s:ℕ)
    (F:Matrix (K₁ p Y) (K₀ p Y) (Poly L)):Prop :=
  ∃ u:Env p Y→ Env p Y→ Key p s→ Poly L,
    ∀ k' k,F k' k = ∑ o,u (y₁ k') (y₀ k) o * raw p s e T ((),s₀ k,o,s₁ k')
namespace Covered
variable {e T} {F G:Matrix (K₁ p Y) (K₀ p Y) (Poly L)}
theorem zero:Covered e T s (0:Matrix (K₁ p Y) (K₀ p Y) (Poly L)) :=
  ⟨fun _ _ _ ↦ 0,by simp⟩
theorem add (h:Covered e T s F) (h':Covered e T s G):Covered e T s (F + G):= by
  obtain ⟨u,hu⟩:= h
  obtain ⟨v,hv⟩:= h'
  exact ⟨u + v,by simp [hu,hv,add_mul,Finset.sum_add_distrib]⟩
theorem sum {ι:Type*} {w:Finset ι} {f:ι→ Matrix (K₁ p Y) (K₀ p Y) (Poly L)}
    (h:∀ i ∈ w,Covered e T s (f i)):Covered e T s (∑ i ∈ w,f i) :=
  Finset.sum_induction _ (Covered e T s) (fun _ _ ↦ add) zero h
theorem smul (h:Covered e T s F) (c:Poly L):Covered e T s (c • F):= by
  obtain ⟨u,hu⟩:= h
  exact ⟨c • u,by simp [hu,Finset.mul_sum,mul_assoc]⟩
variable (e T)
theorem single (o:Key p s) (d:Env p Y→ Env p Y→ Poly L)
    (h:∀ k' k,F k' k = raw p s e T ((),s₀ k,o,s₁ k') * d (y₁ k') (y₀ k)) :
    Covered e T s F:= by
  classical
  refine ⟨fun y z j ↦ if j = o then d y z else 0,fun k' k ↦ ?_⟩
  rw [h,mul_comm]
  simp [ite_mul]
set_option maxHeartbeats 1600000 in
theorem term {a:K₀ p Y} {b:K₁ p Y} (h:WeylOK (growth p s) a b) (ω:Offsets L s) :
    Covered e T s (weyl _ a b * (aMask p Y).shift (jog e T ω)):= by
  let ord (c i):Orders (growth p s i) (extra p i) :=
    { deriv:= a.val (.inl c,i)
      mul:= b.val (.inl c,i)
      deriv_le:= by
        apply le_trans _ (h.bound i c)
        rw [flag_eq_sum]
        exact Nat.le_add_right ..
      mul_le:= by
        have hr:b.val (.inl c,i) + (p.D i - 1) ≤
            a.val (.inl c,i) + (p.D i + extra p i - 1):= h.rise i (some c)
        omega }
  apply single _ _ (fun c ↦ (ω c,ord c)) (fun y z ↦ ∏ j,∏ i,
    op 0 (a.val (.inr j,i)) (b.val (.inr j,i)) ((y i).val j) ((z i).val j))
  intro k' k
  erw [weyl_shift_apply,Fintype.prod_prod_type,Fintype.prod_sum_type,raw_apply]
  simp only [jog_inl,jog_inr]
  rfl
theorem of_filtered (h:Filtered (growth p s) F) (ω:Offsets L s) :
    Covered e T s (F * (aMask p Y).shift (jog e T ω)):= by
  rw [← sum_weyl h.rise]
  simp only [Matrix.sum_mul,Matrix.smul_mul]
  refine sum fun a _ ↦ sum fun b _ ↦ ?_
  by_cases hz:weylCoeff F a b = 0
  · rw [hz,zero_smul]; exact zero
  · exact (term _ _ (h.ok hz) ω).smul _
end Covered
public def toll (R:Type) [CommRing R] (p:Pace L) (Y:Type) [Fintype Y]
    (e:n ↪ Lane L) (ω:Offsets L s) :
    Matrix (K₀ p Y) (K₀ p Y) (MvPolynomial (Vars L) R) :=
  (aMask p Y).shift (slip e ω)
theorem toll_map {R S:Type} [CommRing R] [CommRing S] (p:Pace L) (Y:Type) [Fintype Y]
    (e:n ↪ Lane L) (ω:Offsets L s) (f:R →+* S) :
    (toll R p Y e ω).map (MvPolynomial.map f) = toll S p Y e ω:= by
  rw [toll,shift_map,map_slip,toll]
variable [DecidableEq Y]
public def cross (e:n ↪ Lane L) (ω:Offsets L s) (W:Matrix (K₁ p Y) (K₀ p Y) (Poly L))
    (G' G:StageGauge L Y):Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  G'.back (cMask p Y) * W * toll ℂ p Y e ω * G.g (aMask p Y)
variable {e T} {t:Tiles} {G:t.Pos→ StageGauge L Y} {x x':t.Pos}
theorem Displaces.cross_eq {s':ℕ} {z:Jump L s' n}
    (h:Displaces t p G x x' e T z) (ω:Offsets L s) (W:Matrix (K₁ p Y) (K₀ p Y) (Poly L)) :
    cross e ω W (G x') (G x) =
      ((G x').back (cMask p Y) * W * (G x').g (aMask p Y)) *
        (aMask p Y).shift (slip e ω + vector e T z):= by
  have hc:= ((G x).comm_shift (aMask p Y) (v:= slip e ω) (fun _ _ ↦ rfl))
  rw [cross,Matrix.mul_assoc,toll,← hc,h]
  simp only [Matrix.mul_assoc,shift_mul]
  rw [add_comm]
namespace Room
public def coat (h:Room p s) (o:Key p s) (d:SlowOps p Y) (G:StageGauge L Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  G.g (cMask p Y) * h.knee o d * G.back (aMask p Y)
theorem filtered_coat (h:Room p s) (o:Key p s) (d:SlowOps p Y) (G:StageGauge L Y) :
    Filtered (fee p s) (h.coat o d G) :=
  G.conj (h.filtered o d)
theorem high_cross (h:Room p s) {o:Key p s} (d:SlowOps p Y)
    (hmove:Displaces t p G x x' e T (jump e (offsets o))) :
    cross e (offsets o) (h.coat o d (G x')) (G x') (G x) = h.swing e T o d:= by
  rw [hmove.cross_eq,coat,← Matrix.mul_assoc,← Matrix.mul_assoc,Gauge.back_g,Matrix.one_mul,
    Matrix.mul_assoc (h.knee o d),Gauge.back_g,Matrix.mul_one]
  rfl
theorem low_cross (h:Room p s) (ω:Offsets L s) {W:Matrix (K₁ p Y) (K₀ p Y) (Poly L)}
    {F:Matrix (K₀ p Y) (K₀ p Y) (Poly L)}
    (hW:Filtered (fee p s) W) (hF:Filtered (added p) F)
    (hmove:∃ z:Jump L (s+1) n,Displaces t p G x x' e T z) :
    Covered e T (s+1) (cross e ω W (G x') (G x) * F):= by
  obtain ⟨z,hz⟩:= hmove
  obtain ⟨ω',he⟩:= replace_jump (Y:= Y) e T ω z
  rw [hz.cross_eq,he,Matrix.mul_assoc,← center_mul_shift,← Matrix.mul_assoc]
  exact Covered.of_filtered _ _ ((((G x').back_conj hW).mul (hF.center _)).mono h.next) ω'
end Room
end OAT.CurvePeriods.Bridge
end
end
end

-- CurvePeriods.Bridge.Game
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker
variable {L:ℕ} {t:Tiles} {p:Pace L} {Y n:Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e:n ↪ Lane L} {s:ℕ} {hi:Matrix n n ℂ}
section
variable (t p Y)
public abbrev Front:= K₀ p Y × (t.Head p × t.Code L)
public abbrev Rear:= K₁ p Y × (t.Head p × t.Code L)
public abbrev Fore:= K₀ p Y × t.Deck p
public abbrev Aft:= K₁ p Y × t.Deck p
public abbrev Call (s:ℕ):= Key p s × (SlowOps p Y × t.Head p × t.Head p)
public abbrev Format (s:ℕ) [NeZero (M p)]:Shape :=
  stockShape p s Y (t.bundle p)
public structure Script (s:ℕ) (P:Type) where
  send:Matrix (t.Tracks L) (t.Code L) P
  read:Matrix (t.Code L) (t.Tracks L) P
  pre:t.Pos→ Matrix (K₀ p Y) (K₀ p Y) P
  exit:t.Pos→ Matrix (K₁ p Y) (K₁ p Y) P
  follow:Rep L→ Call t p Y s→ Matrix (t.Deck p) (t.Deck p) P
  act:Call t p Y s→ t.Pos→ Matrix (K₁ p Y) (K₀ p Y) P
end
section
variable {P U V:Type}
variable (p)
public def localAt [Zero P] (j:Rep L) (A:t.Pos→ Matrix U V P) :
    Matrix (U × (t.Deck p)) (V × (t.Deck p)) P :=
  Matrix.blockDiagonal (fun x ↦ A (t.whereAt j x))
theorem localAt_mul [Semiring P] {V':Type} [Fintype V] (j:Rep L)
    (A:t.Pos→ Matrix U V P) (B:t.Pos→ Matrix V V' P) :
    localAt p j A * localAt p j B = localAt p j (fun x ↦ A x * B x) :=
  (Matrix.blockDiagonal_mul ..).symm
theorem localAt_one [Semiring P] [DecidableEq U] (j:Rep L) :
    localAt p j (fun _:t.Pos ↦ (1:Matrix U U P)) = 1 :=
  Matrix.blockDiagonal_one
end
section
variable {P:Type} [CommSemiring P] (j:Rep L)
public def activeSplit:(Fore t p Y) ≃ (t.GateIdx p Y) × t.Rest L :=
  ((Equiv.refl _).prodCongr (t.layer p j)).trans (Equiv.prodAssoc ..).symm
public def play (A:Matrix (t.GateIdx p Y) (t.GateIdx p Y) P):Matrix (Fore t p Y) (Fore t p Y) P :=
  (A ⊗ₖ (1:Matrix (t.Rest L) (t.Rest L) P)).submatrix (activeSplit j) (activeSplit j)
omit [Fintype Y] [DecidableEq Y] in
theorem play_add (A B:Matrix (t.GateIdx p Y) (t.GateIdx p Y) P) :
    play j (A + B) = play j A + play j B:= by
  rw [play,Matrix.add_kronecker]; rfl
omit [Fintype Y] [DecidableEq Y] in
theorem play_apply (A:Matrix (t.GateIdx p Y) (t.GateIdx p Y) P) (x y) :
    play j A x y = if (activeSplit j x).2 = (activeSplit j y).2 then
      A (activeSplit j x).1 (activeSplit j y).1 else 0:= by
  simp [play,Matrix.one_apply]
omit [Fintype Y] [DecidableEq Y] in
theorem play_cut (A:Matrix (t.GateIdx p Y) (t.GateIdx p Y) P) (x y) :
    cut (play j A) x y = if (t.layer p j x).2 = (t.layer p j y).2 then
      cut A (t.layer p j x).1 (t.layer p j y).1 else 0:= by
  apply Matrix.ext
  intro k l
  rw [cut_apply,play_apply]
  change (if (t.layer p j x).2 = (t.layer p j y).2 then _ else _) = _
  split <;> rfl
omit [Fintype Y] in
theorem play_put (X:Matrix (t.Slot p) (t.Slot p) P) :
    play (Y:= Y) j ((1:Matrix (K₀ p Y) (K₀ p Y) P) ⊗ₖ X) =
      (1:Matrix (K₀ p Y) (K₀ p Y) P) ⊗ₖ t.put j X:= by
  apply Matrix.ext
  rintro ⟨k,x⟩ ⟨l,y⟩
  rw [play_apply,Matrix.kroneckerMap_apply,Matrix.kroneckerMap_apply,put_apply]
  change (if (t.layer p j x).2 = (t.layer p j y).2 then _ else _) = _
  split
  · rfl
  · rw [mul_zero]
end
section
variable {R:Type} [CommRing R]
public def twist (t:Tiles) (p:Pace L) (Y:Type) [Fintype Y] [DecidableEq Y]
    (j:Rep L) (P:Type) [Semiring P]:Matrix (Aft t p Y) (Aft t p Y) P :=
  1 ⊗ₖ t.spin p j P
namespace Script
variable (S:Script t p Y s (MvPolynomial (Vars L) R))
public def feed:Matrix (Fore t p Y) (Front t p Y) (MvPolynomial (Vars L) R) :=
  (1:Matrix _ _ (MvPolynomial (Vars L) R)) ⊗ₖ ((1:Matrix _ _ (MvPolynomial (Vars L) R)) ⊗ₖ S.send)
public def drain:Matrix (Rear t p Y) (Aft t p Y) (MvPolynomial (Vars L) R) :=
  (1:Matrix _ _ (MvPolynomial (Vars L) R)) ⊗ₖ ((1:Matrix _ _ (MvPolynomial (Vars L) R)) ⊗ₖ S.read)
public def finish (j:Rep L):Matrix (Rear t p Y) (Aft t p Y) (MvPolynomial (Vars L) R) :=
  S.drain * twist t p Y j (MvPolynomial (Vars L) R) * localAt p j S.exit
public def step (e:n ↪ Lane L) (j:Rep L) (b:(Call t p Y s)):Matrix (Aft t p Y) (Fore t p Y) (MvPolynomial (Vars L) R) :=
  localAt p j (S.act b) * (toll R p Y e (offsets b.1) ⊗ₖ S.follow j b)
public def playOne (e:n ↪ Lane L) (A:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (MvPolynomial (Vars L) R)) (j:Rep L) (b:(Call t p Y s)) :
    Matrix (Rear t p Y) (Front t p Y) (MvPolynomial (Vars L) R) :=
  S.finish j * (S.step e j b * play j A) * localAt p j S.pre * S.feed
public def playAll (e:n ↪ Lane L) (A:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (MvPolynomial (Vars L) R)) (b:(Call t p Y s)) :=
  ∑ j,S.playOne e A j b
theorem playOne_add (e:n ↪ Lane L) (A B:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (MvPolynomial (Vars L) R)) (j:Rep L) (b:(Call t p Y s)) :
    S.playOne e (A + B) j b = S.playOne e A j b + S.playOne e B j b:= by
  simp only [playOne,play_add,Matrix.mul_add,Matrix.add_mul]
end Script
end
section
variable [NeZero (M p)]
public def front (a:((Format t p Y s)).A) (w:((Format t p Y s)).W):Front t p Y :=
  (pack₀ a.1 a.2.1,a.2.2,w.2)
public def rear (c:((Format t p Y s)).C):Rear t p Y :=
  (pack₁ c.1 c.2.1,c.2.2)
public def exportTensor {P:Type} (F:(Call t p Y s)→ Matrix (Rear t p Y) (Front t p Y) P) (x:((Format t p Y s)).Idx):P :=
  F x.2.2.1 (rear x.2.2.2) (front x.2.1 x.1)
end
theorem play_gauged (j:Rep L) (G:t.Pos→ StageGauge L Y)
    (F:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) :
    play j (gauged t p G F) =
      localAt p j (fun x ↦ (G x).g (aMask p Y)) * play j F * localAt p j (fun x ↦ (G x).back (aMask p Y)):= by
  apply cut_ext
  intro x y
  rw [localAt,localAt,cut_mul_diag,cut_diag_mul,play_cut,play_cut]
  split
  · rw [gauged,cut_mul_diag,cut_diag_mul]
    rfl
  · rw [Matrix.mul_zero,Matrix.zero_mul]
namespace Script
variable (S:Script t p Y s (Poly L))
section
variable (G:t.Pos→ StageGauge L Y)
public def loadAt (x:t.Pos):Matrix (K₀ p Y) (K₀ p Y) (Poly L) :=
  (G x).back (aMask p Y) * S.pre x
public def unload (j:Rep L):Matrix (Rear t p Y) (Aft t p Y) (Poly L) :=
  S.finish j * localAt p j (fun x ↦ (G x).g (cMask p Y))
public def between (e:n ↪ Lane L) (j:Rep L) (b:(Call t p Y s)):Matrix (Aft t p Y) (Fore t p Y) (Poly L) :=
  localAt p j (fun x ↦ (G x).back (cMask p Y)) * S.step e j b * localAt p j (fun x ↦ (G x).g (aMask p Y))
theorem gauged_one (F:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) (e:n ↪ Lane L) (j:Rep L) (b:(Call t p Y s)) :
    S.playOne e (gauged t p G F) j b =
      S.unload G j * (S.between G e j b * play j F) * localAt p j (S.loadAt G) * S.feed:= by
  rw [playOne,play_gauged,unload,between]
  unfold loadAt
  rw [← localAt_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (localAt _ _ (fun x ↦ (G x).g (cMask p Y))),localAt_mul]
  simp only [Clock.Gauge.g_back,localAt_one,Matrix.one_mul]
theorem between_cut (e:n ↪ Lane L) (j:Rep L) (b:(Call t p Y s)) (x y:(t.Deck p)) :
    cut (S.between G e j b) x y =
      S.follow j b x y • cross e (offsets b.1) (S.act b (t.whereAt j x))
        (G (t.whereAt j x)) (G (t.whereAt j y)):= by
  unfold between step localAt
  rw [cut_mul_diag,cut_diag_mul,cut_diag_mul,cut_kronecker,cross,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc]
end
end Script
namespace Exchange
variable (E:Exchange t p Y e s hi)
public def ride (b:(Call t p Y s)):t.Start→ t.P :=
  E.move (jump e (offsets b.1))
public def route (j:Rep L) (b:(Call t p Y s)) (x y:(t.Deck p)):Prop :=
  t.Ride (E.ride b) (t.whereAt j x) (t.whereAt j y)
theorem scored (b:(Call t p Y s)):t.Scored (E.ride b) :=
  E.score_move _
end Exchange
namespace Script
open Clock
public structure Legal (S:Script t p Y s (Poly L)) (E:Exchange t p Y e s hi):Prop where
  filtered (b x):Filtered (fee p s) (S.act b x)
  routed (j b):Routed (E.route j b) (S.follow j b)
theorem Legal.covered (h:Room p s) {S:Script t p Y s (Poly L)}
    {E:Exchange t p Y e s hi} (hS:S.Legal E)
    {T:Matrix n n ℂ} {G:t.Pos→ StageGauge L Y} {F:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)}
    (hG:∀ z a d,∃ z':Jump L (s+1) n,
      Displaces t p G (t.start a,d) (E.move z a,d) e T z')
    (hF:∀ i j,Filtered (added p) (cut F i j))
    (j:Rep L) (b:(Call t p Y s)) (x y:(t.Deck p)) :
    Covered e T (s+1) (cut (S.between G e j b * play j F) x y):= by
  rw [cut_mul]
  refine .sum fun v _ ↦ ?_
  rw [between_cut,Matrix.smul_mul]
  by_cases hz:S.follow j b x v = 0
  · rw [hz,zero_smul]; exact .zero
  apply Covered.smul
  apply h.low_cross _ (hS.filtered ..)
  · rw [play_cut]; split
    · exact hF ..
    · exact .zero
  · obtain ⟨a,d,hv,hx⟩:= hS.routed j b hz
    rw [hv,hx]
    exact hG _ a d
end Script
namespace Exchange
variable (E:Exchange t p Y e s hi)
public def order (b:(Call t p Y s)):= t.order (E.ride b) b.2.2
public def perfect:= ideal t p E.G E.X
variable (h:Room p s) (ξ:ℂ)
public def blueprint (E:Exchange t p Y e s hi) (h:Room p s) (ξ:ℂ) :
    Script t p Y s (Poly L) where
  send:= (t.sendCode L ξ).map C
  read:= (t.readCode L ξ).map C
  pre x:= (E.G x).g (aMask p Y)
  exit x:= (E.G x).back (cMask p Y)
  follow j b:= (t.post j E.X (E.order b)).map C
  act b x:= h.coat b.1 b.2.1 (E.G x)
theorem legal:(E.blueprint h ξ).Legal E where
  filtered _ _:= h.filtered_coat ..
  routed _ _:= (t.post_ride ..).map C (map_zero _)
theorem load (x:t.Pos):(E.blueprint h ξ).loadAt E.G x = 1 :=
  (E.G x).back_g _
theorem unload (j:Rep L) :
    (E.blueprint h ξ).unload E.G j =
      (E.blueprint h ξ).drain * twist t p Y j (Poly L):= by
  rw [Script.unload,Script.finish,Matrix.mul_assoc,localAt_mul]
  have hg:(fun x ↦ (E.blueprint h ξ).exit x * (E.G x).g (cMask p Y)) = fun _ ↦ 1 :=
    funext fun x ↦ (E.G x).back_g _
  rw [hg,localAt_one,Matrix.mul_one]
theorem between (j:Rep L) (b:(Call t p Y s)) :
    (E.blueprint h ξ).between E.G e j b =
      h.swing e hi b.1 b.2.1 ⊗ₖ (E.blueprint h ξ).follow j b:= by
  apply cut_ext
  intro x y
  rw [Script.between_cut,cut_kronecker]
  by_cases hz:(E.blueprint h ξ).follow j b x y = 0
  · rw [hz,zero_smul,zero_smul]
  refine congrArg (_ • ·) (h.high_cross b.2.1 ?_)
  obtain ⟨a,d,hy,hx⟩:= (E.legal h ξ).routed j b hz
  rw [hy,hx]
  exact E.displaces _ a d
public def response (E:Exchange t p Y e s hi) (h:Room p s) (ξ:ℂ) (b:(Call t p Y s)) :
    Matrix (t.Deck p) (t.Deck p) ℂ →+ Matrix (Rear t p Y) (Front t p Y) (Poly L) where
  toFun Q:= (E.blueprint h ξ).drain * (h.swing e hi b.1 b.2.1 ⊗ₖ Q.map (C (σ:= Vars L))) *
    (E.blueprint h ξ).feed
  map_zero':= by simp
  map_add' Q Q':= by simp [Matrix.map_add _ (map_add _),Matrix.kronecker_add,Matrix.mul_add,Matrix.add_mul]
theorem perfect_one (j:Rep L) (b:(Call t p Y s)) :
    (E.blueprint h ξ).playOne e E.perfect j b =
      E.response h ξ b (t.earned j E.X (E.order b)):= by
  rw [perfect,ideal,Script.gauged_one,funext (E.load h ξ),localAt_one,Matrix.mul_one,
    unload,between,play_put,twist,← Matrix.mul_kronecker_mul,Matrix.mul_one,
    Matrix.mul_assoc (E.blueprint h ξ).drain,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [response,AddMonoidHom.coe_mk,ZeroHom.coe_mk,earned,Matrix.map_mul,Matrix.map_mul,
    spin_map,put_map]
  rfl
theorem perfect_all (b:(Call t p Y s)) :
    (E.blueprint h ξ).playAll e E.perfect b - E.response h ξ b (E.order b) =
      -E.response h ξ b (t.remnant E.X (E.order b) (Fin.last _)):= by
  simp only [Script.playAll,perfect_one,← map_sum,telescope,map_sub]
  abel
variable {ξ}
theorem order_response (hξ:ξ ≠ 0) (b:(Call t p Y s)) :
    E.response h ξ b (E.order b) =
      h.swing e hi b.1 b.2.1 ⊗ₖ
        (t.unitMat b.2.2 ⊗ₖ (translateMat (t.wire L) (t.wire L)
          (ξ * t.stepCode L (E.ride b)))ᵀ).map (C (σ:= Vars L)):= by
  rw [response,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Script.drain,Script.feed,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    order,Tiles.order,mapMat_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,← (E.scored b).code _ hξ,mapMat_kronecker,
    Matrix.map_mul,Matrix.map_mul]
  rfl
variable [NeZero (M p)]
public def path (E:Exchange t p Y e s hi) (h:Room p s)
    (x:(Format t p Y s).Idx):Polynomial (Poly L) :=
  let b:= x.2.2.1
  let i:= front x.2.1 x.1
  let k:= rear x.2.2.2
  Polynomial.C (h.swing e hi b.1 b.2.1 k.1 i.1) *
    (Polynomial.C (C (t.unitMat b.2.2 k.2.1 i.2.1)) *
      pascal (Polynomial.X * Polynomial.C (C (t.stepCode L (E.ride b)))) i.2.2.val k.2.2.val)
private theorem eval_pascal (x:Polynomial (Poly L)) (j k) (y) :
    (pascal x j k).eval y = pascal (x.eval y) j k :=
  map_pascal (Polynomial.evalRingHom y) x j k
theorem path_order (hξ:ξ ≠ 0) (x) :
    (E.path h x).eval (C ξ) = exportTensor (fun b ↦ E.response h ξ b (E.order b)) x:= by
  rw [exportTensor,E.order_response h hξ]
  simp only [path,Polynomial.eval_mul,eval_pascal,Polynomial.eval_C,Polynomial.eval_X,
    Matrix.kroneckerMap_apply,Matrix.map_apply,Matrix.transpose_apply,
    translateMat_eq_pascal,map_mul,map_pascal]
theorem path_zero (x) :
    (E.path h x).eval 0 = pump e (fun _ ↦ hi) (stock p s Y (t.bundle p) x):= by
  simp only [path,Polynomial.eval_mul,Polynomial.eval_C,eval_pascal,Polynomial.eval_X,
    zero_mul,pascal_zero,front,rear,h.high,stock,Shape.tmul,map_mul,
    Function.comp_apply,pump_C,Bundle.tensor]
  rw [mul_assoc,Bundle.map_tensorOver]
  refine congrArg₂ (· * ·) rfl ?_
  simp only [Bundle.tensorOver,Shape.split,Equiv.coe_fn_mk,unitMat,Matrix.single,
    Matrix.of_apply,apply_ite C,map_one,map_zero,← Fin.ext_iff]
  simp only [ite_mul,one_mul,zero_mul]
  simp only [mul_ite,mul_one,mul_zero,← ite_and]
  simp only [and_assoc,and_comm,eq_comm]
end Exchange
end OAT.CurvePeriods.Bridge
end
end
end

section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker
variable {L:ℕ} {t:Tiles} {p:Pace L} {Y n:Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e:n ↪ Lane L} {s:ℕ} {hi:Matrix n n ℂ}
open Shape
section
variable {A B D E R:Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
  [CommSemiring R] (φ:ℂ →+* R)

-- 网格张量的非零项恰由四条边上的标号决定。
private theorem mesh_sum (f:(mesh A B D E).Idx→ R) :
    (∑ z,(φ ∘ meshTensor A B D E) z * f z) =
    ∑ a,∑ b,∑ d,∑ e,f ((a,b),(a,d),(d,b,e),e):= by
  classical
  let ι:A × B × D × E→ (mesh A B D E).Idx :=
    fun ⟨a,b,d,e⟩ => ((a,b),(a,d),(d,b,e),e)
  have hi:Function.Injective ι:= by
    rintro ⟨a,b,d,e⟩ ⟨a',b',d',e'⟩ h
    simp [ι] at h
    simp_all
  have hs:= Fintype.sum_of_injective ι hi (fun z => f (ι z))
    (fun z => (φ ∘ meshTensor A B D E) z * f z)
  refine Eq.trans (hs ?_ ?_).symm ?_
  · rintro ⟨⟨a,b⟩,⟨a',d⟩,⟨d',b',e⟩,e'⟩ h
    have hn:¬(a = a' ∧ b = b' ∧ d = d' ∧ e = e'):= by
      rintro ⟨rfl,rfl,rfl,rfl⟩
      exact h ⟨(a,b,d,e),rfl⟩
    simp [meshTensor,meshTensorOver,hn]
  · rintro ⟨a,b,d,e⟩
    simp [ι,meshTensor,meshTensorOver]
  · simp only [Fintype.sum_prod_type,ι]

private theorem mesh_pair_sum {X:Shape} (T:X.Idx→ R)
    (f:(X.prod (mesh A B D E)).Idx→ R) :
    (∑ z,tmul T (φ ∘ meshTensor A B D E) z * f z) =
    ∑ a,∑ b,∑ d,∑ e,∑ x,T x * f (pair x ((a,b),(a,d),(d,b,e),e)):= by
  rw [sum_pair,Finset.sum_comm]
  have h (y:(mesh A B D E).Idx) :
      (∑ x,tmul T (φ ∘ meshTensor A B D E) (pair x y) * f (pair x y)) =
      (φ ∘ meshTensor A B D E) y * ∑ x,T x * f (pair x y):= by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [tmul_pair]
    ac_rfl
  simp_rw [h]
  exact mesh_sum φ (fun y => ∑ x,T x * f (pair x y))
end
section
variable {A B U X O Z K I R:Type}
  [Fintype A] [Fintype B] [Fintype U] [Fintype X] [Fintype O] [Fintype Z]
  [Fintype K] [Fintype I] [CommSemiring R]
  [DecidableEq X] [DecidableEq Z] [DecidableEq A] [DecidableEq B]

-- 把两个外部指标从三重和中提到最前面。
private theorem sum_lift_two {C D:Type} [Fintype C] [Fintype D]
    (v:A→ C→ D→ K→ I→ R) :
    (∑ a,∑ c,∑ d,∑ k,∑ i,v a c d k i) =
    ∑ k,∑ i,∑ a,∑ c,∑ d,v a c d k i:= by
  have h:= Finset.sum_comm (s:= Finset.univ) (t:= Finset.univ)
    (f:= fun (x:A × C × D) (y:K × I) => v x.1 x.2.1 x.2.2 y.1 y.2)
  simpa only [Fintype.sum_prod_type] using h

private theorem wire_sum (f:Unit × X × O × Z→ R) (w:R) (g:K→ R)
    (h:A→ B × U→ O→ R) (r:I→ U→ R)
    (sx:K→ X) (ak:K→ A) (sz:I→ Z) (bi:I→ B) :
    (∑ a:A,∑ b:B × U,∑ x:Unit × X × O × Z,
      f x * (w * (∑ k,if x.2.1 = sx k ∧ a = ak k then g k else 0) *
        h a b x.2.2.1 * (∑ i,if x.2.2.2 = sz i ∧ b.1 = bi i then r i b.2 else 0))) =
    ∑ k,∑ i,∑ u,w * g k * (∑ o,h (ak k) (bi i,u) o * f ((),sx k,o,sz i)) * r i u:= by
  classical
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum_lift_two,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  let ι:U × O→ A × (B × U) × Unit × X × O × Z :=
    fun q => (ak k,(bi i,q.1),(),sx k,q.2,sz i)
  have hi:Function.Injective ι:= by
    rintro ⟨u,o⟩ ⟨v,o'⟩ eq
    simpa [ι] using eq
  let lhs (z:A × (B × U) × Unit × X × O × Z) :=
    f z.2.2 * (w * (if z.2.2.2.1 = sx k ∧ z.1 = ak k then g k else 0) *
      h z.1 z.2.1 z.2.2.2.2.1 * (if z.2.2.2.2.2 = sz i ∧ z.2.1.1 = bi i then r i z.2.1.2 else 0))
  let rhs (q:U × O):= w * g k * (h (ak k) (bi i,q.1) q.2 * f ((),sx k,q.2,sz i)) * r i q.1
  have hs:(∑ q,rhs q) = ∑ z,lhs z:= by
    apply Fintype.sum_of_injective ι hi
    · rintro ⟨a,⟨b,u⟩,⟨⟩,x,o,z⟩ hn
      by_cases hx:x = sx k ∧ a = ak k
      · have hz:¬(z = sz i ∧ b = bi i):= by
          rintro ⟨rfl,rfl⟩
          rcases hx with ⟨rfl,rfl⟩
          exact hn ⟨(u,o),rfl⟩
        simp [lhs,hz]
      · simp [lhs,hx]
    · rintro ⟨u,o⟩
      simp only [ι,lhs,rhs,and_self,if_true,eq_self]
      ac_rfl
  simpa only [Fintype.sum_prod_type,lhs,rhs] using hs.symm
end
public def broadcast (J:Type) [Fintype J]:(mesh Unit J J J).Idx→ ℂ :=
  meshTensor Unit J J J
set_option maxHeartbeats 1600000 in
theorem res_broadcast {P:Type} [CommSemiring P] {X Z:Shape} {J:Type} [Fintype J]
    {f:X.Idx→ P} {g:J→ Z.Idx→ P}
    (φ:ℂ →+* P) (h:∀ j,Res f (g j)) :
    Res (tmul f (φ ∘ broadcast J)) (∑ j,g j):= by
  classical
  choose F hF using h
  let q:(X.prod (mesh Unit J J J)).Local Z P:= .mk
    (fun i ↦ (F i.2.2).w i.1)
    (fun i ↦ (F i.2.2).a i.1)
    (fun i k ↦ if i.2.1 = i.2.2.1 ∧ i.2.1 = i.2.2.2 then (F i.2.1).b i.1 k else 0)
    (fun i ↦ (F i.2).c i.1)
  refine ⟨q,funext fun x ↦ ?_⟩
  simp only [hF,Finset.sum_apply,act,broadcast]
  rw [mesh_pair_sum]
  conv_rhs => rw [Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro b _
  symm
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single b]
    · simp [pair,split,Local.kernel,q]
    · intro i _ hi
      simp [pair,split,Local.kernel,q,Ne.symm hi]
    · simp
  · intro d _ hd
    simp [pair,split,Local.kernel,q,hd]
  · simp
public abbrev regAB (t:Tiles) (p:Pace L) (Y:Type) [Fintype Y] :=
  Env p Y × t.Head p × t.D
public abbrev regBC (t:Tiles) (p:Pace L) (Y:Type) [Fintype Y] :=
  Env p Y × t.Deck p
public abbrev regWB (t:Tiles) (L:ℕ):= t.P × t.Rest L
section
variable (t p Y)
public abbrev regMesh:= meshTensor t.D (regWB t L) (regAB t p Y) (regBC t p Y)
public abbrev regular:= tmul (regMesh t p Y) (broadcast (Rep L))
public abbrev thinMesh (D:Type) [Fintype D] :=
  meshTensor t.Track (t.Rest L) D (Aft t p Y)
public abbrev thin (D:Type) [Fintype D]:= tmul (thinMesh t p Y D) (broadcast (Rep L))
end
public structure Allowance (t:Tiles) (p:Pace L) (Y:Type) [Fintype Y]
    [NeZero (M p)] (s:ℕ):Prop where
  reg:Passive L (regular t p Y) p.light (regularCost p Y (t.bundle p))
  thin {D:Type} [Fintype D]
    (h:(Fintype.card D:ℝ) ≤
      Real.exp (-100 * (R L:ℝ)) * Fintype.card (t.GateIdx p Y)) :
    Passive L (thin t p Y D) p.light (thinCost p s Y (t.bundle p))
namespace Script
variable (S:Script t p Y s (Poly L)) (j:Rep L)
section
variable (load:t.Pos→ Matrix (K₀ p Y) (K₀ p Y) (Poly L))
  (mid:Call t p Y s→ Matrix (Aft t p Y) (Fore t p Y) (Poly L))
  (out:Matrix (Rear t p Y) (Aft t p Y) (Poly L))
variable [NeZero (M p)]
public def output:((Format t p Y s)).Idx→ (Poly L) :=
  exportTensor (fun b ↦ out * mid b * localAt p j load * S.feed)
public def source (a:((Format t p Y s)).A) (k:K₀ p Y) (d:t.D):(Poly L) :=
  load (a.2.2.1,d) k (pack₀ a.1 a.2.1)
set_option maxHeartbeats 1600000 in
theorem expansion (w a b c) :
    S.output j load mid out (w,a,b,c) =
      ∑ v,∑ k,∑ y,S.send v w.2 * source load a k (v j).1 *
        mid b y (k,a.2.2,v) * out (rear c) y:= by
  simp only [output,exportTensor,Matrix.mul_apply,localAt,Matrix.blockDiagonal_apply,
    feed,front,Matrix.kroneckerMap_apply,Matrix.one_apply,source,whereAt]
  simp only [Fintype.sum_prod_type (α₁:= K₀ p Y),Fintype.sum_prod_type (α₁:= t.Head p),
    Prod.mk.injEq,ite_and,mul_ite,ite_mul,one_mul,zero_mul,mul_zero]
  simp only [Finset.sum_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl
theorem expose_symm (σ:t.Track × t.Rest L) :
    (t.expose j).symm σ j = σ.1:= by
  exact congrArg Prod.fst ((t.expose j).apply_symm_apply σ)
theorem expansion' (w a b c) :
    S.output j load mid out (w,a,b,c) =
      ∑ σ:t.Track × t.Rest L,∑ k,∑ y,
        S.send ((t.expose j).symm σ) w.2 * source load a k σ.1.1 *
        mid b y (k,a.2.2,(t.expose j).symm σ) * out (rear c) y:= by
  rw [expansion,← (t.expose j).symm.sum_comp]
  simp only [expose_symm]
set_option maxHeartbeats 1600000 in
theorem realize_regular {lo:Matrix n n ℂ}
    (hmid:∀ b z z',Covered e lo (s+1) (cut (mid b) z' z)) :
    Res (tmul (raw p (s + 1) e lo) (C ∘ regMesh t p Y))
      (S.output j load mid out):= by
  classical
  choose coeff hc using hmid
  simp only [cut_apply] at hc
  let wires:= mesh t.D (regWB t L) (regAB t p Y) (regBC t p Y)
  let refill (d:t.D) (l:regWB t L):= (t.expose j).symm ((d,l.1),l.2)
  let q:((scalarShape p (s+1)).prod wires).Local (Format t p Y s) (Poly L):= .mk
    (fun w w' ↦ S.send (refill w.2.1 w.2.2) w'.2)
    (fun a a' ↦ ∑ i,
      if a.1 = s₀ i ∧ a.2.2 = (y₀ i,a'.2.2,a.2.1) then source load a' i a.2.1 else 0)
    (fun b b' ↦
      let ab:= b.2.1
      let wb:= b.2.2.1
      let bc:= b.2.2.2
      coeff b' (ab.2.1,refill ab.2.2 wb) bc.2 bc.1 ab.1 b.1)
    (fun c c' ↦ ∑ i,if c.1 = s₁ i ∧ c.2.1 = y₁ i then out (rear c') (i,c.2.2) else 0)
  refine ⟨q,?_⟩
  funext x
  rcases x with ⟨w,a,b,c⟩
  rw [expansion']
  simp_rw [Fintype.sum_prod_type (α₁:= K₁ p Y),hc]
  rw [Shape.act]
  unfold regMesh
  rw [mesh_pair_sum]
  simp only [pair,split,Local.kernel,q,Local.w_mk,Local.a_mk,
    Local.b_mk,Local.c_mk,refill]
  simp only [Fintype.sum_prod_type (α₁:= t.Track),Fintype.sum_prod_type (α₁:= t.D),
    Fintype.sum_prod_type (α₁:= t.P)]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro l _
  exact (wire_sum (raw p (s+1) e lo) (S.send ((t.expose j).symm ((d,v),l)) w.2)
    (fun k => source load a k d)
    (fun (ab:regAB t p Y) (bc:regBC t p Y) o =>
      coeff b (ab.2.1,(t.expose j).symm ((ab.2.2,v),l)) bc.2 bc.1 ab.1 o)
    (fun i u => out (rear c) (i,u)) s₀ (fun k => (y₀ k,a.2.2,d)) s₁ y₁).symm
variable {D:Type} [Fintype D]
set_option maxHeartbeats 1600000 in
theorem realize_thin (V:Matrix D (t.GateIdx p Y) (Poly L)) (U:(Call t p Y s)→ (Aft t p Y)→ t.Rest L→ D→ (Poly L))
    (hs:∀ b y k h σ,
      mid b y (k,h,(t.expose j).symm σ) = ∑ d,U b y σ.2 d * V d (k,h,σ.1)) :
    Res (C ∘ thinMesh t p Y D) (S.output j load mid out):= by
  let q:(mesh t.Track (t.Rest L) D (Aft t p Y)).Local (Format t p Y s) (Poly L):= .mk
    (fun w w' ↦ S.send ((t.expose j).symm w) w'.2)
    (fun a a' ↦ ∑ i,source load a' i a.1.1 * V a.2 (i,a'.2.2,a.1))
    (fun b b' ↦ U b' b.2.2 b.2.1 b.1)
    (fun c c' ↦ out (rear c') c)
  refine ⟨q,?_⟩
  funext x
  rcases x with ⟨w,a,b,c⟩
  rw [expansion']
  rw [Shape.act]
  unfold thinMesh
  rw [mesh_sum]
  simp only [hs,Local.kernel,q,Local.w_mk,Local.a_mk,Local.b_mk,Local.c_mk,
    Fintype.sum_prod_type (α₁:= t.Track),Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm_cycle]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl
end
variable [NeZero (M p)]
set_option maxHeartbeats 1600000 in
theorem term_thin {D:Type} [Fintype D] (e:n ↪ Lane L)
    (U:Matrix (t.GateIdx p Y) D (Poly L)) (V:Matrix D (t.GateIdx p Y) (Poly L)) :
    Res (C ∘ thinMesh t p Y D) (exportTensor (S.playOne e (U * V) j)):= by
  refine S.realize_thin j S.pre (fun b ↦ S.step e j b * play j (U * V)) (S.finish j)
    V (fun b y r d ↦ ∑ i:(Fore t p Y),S.step e j b y i *
      if (activeSplit j i).2 = r then U (activeSplit j i).1 d else 0) ?_
  intro b y k h σ
  have hsplit:activeSplit j (k,h,(t.expose j).symm σ) = ((k,h,σ.1),σ.2):= by
    simp [activeSplit,layer]
  simp only [Matrix.mul_apply,play_apply,hsplit]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:(activeSplit j i).2 = σ.2 <;> simp [hi,Finset.mul_sum,mul_assoc]
theorem sum_terms (e:n ↪ Lane L) (A:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) :
    exportTensor (S.playAll e A) = ∑ j,exportTensor (S.playOne e A j):= by
  funext x
  simp only [exportTensor,playAll,Matrix.sum_apply,Finset.sum_apply]
theorem sum_thin {D:Type} [Fintype D] (e:n ↪ Lane L)
    (U:Matrix (t.GateIdx p Y) D (Poly L)) (V:Matrix D (t.GateIdx p Y) (Poly L)) :
    Res (C ∘ thin t p Y D) (exportTensor (S.playAll e (U * V))):= by
  rw [thin,map_tmul,sum_terms]
  exact res_broadcast _ (fun _ ↦ S.term_thin ..)
theorem sum_regular {lo:Matrix n n ℂ} {G:t.Pos→ StageGauge L Y} {F:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)}
    (h:∀ j b x y,Covered e lo (s+1) (cut (S.between G e j b * play j F) x y)) :
    Res (tmul (raw p (s+1) e lo) (C ∘ regular t p Y))
      (exportTensor (S.playAll e (gauged t p G F))):= by
  rw [regular,map_tmul,sum_terms]
  apply (res_assoc' ..).trans
  apply res_broadcast
  intro i
  rw [funext (S.gauged_one G F e i)]
  exact S.realize_regular i (S.loadAt G) (fun b ↦ S.between G e i b * play i F)
    (S.unload G i) (fun _ _ _ ↦ h ..)
variable {S}
open scoped Matrix.Norms.Operator OAT.MvPolynomialNorm
theorem Legal.low {E:Exchange t p Y e s hi} (hS:S.Legal E)
    (room:Room p s) (allow:Allowance t p Y s)
    {lo:Matrix n n ℂ} {A:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)}
    (hA:LowExchange p e s lo E.move A) :
    ∃ B:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L),‖A - B‖ ≤ gateError p ∧
      LowModel p s Y (t.bundle p) e lo (exportTensor (S.playAll e B)):= by
  obtain ⟨G,F,X,hG,hF,hX,he⟩:= hA
  obtain ⟨D,i,hc,U,V,rfl⟩:= hX
  refine ⟨_,he,_,_,?_,⟨_,_,allow.reg,S.sum_regular (hS.covered room hG hF)⟩,
    ⟨_,_,allow.thin hc,S.sum_thin e U V⟩⟩
  funext x
  simp only [exportTensor,playAll,playOne_add,Finset.sum_add_distrib,Pi.add_apply,
    Matrix.add_apply]
end Script
end OAT.CurvePeriods.Bridge
end
end
end

-- CurvePeriods.Bridge.Allowance
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Filter Pace Seed Tiles Shape
open OAT.Tensor (bits bits_eq bits_prod bits_congr bits_nonneg bits_subsingleton)
variable {L:ℕ} {t:Tiles} {p:Pace L} {Y:Type} [Fintype Y]
section
variable {U V:Type} [Fintype U] [Fintype V]
private theorem log2_lb:(1/2:ℝ) ≤ Real.log 2:= by
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ) < 2)]
private theorem log2_ub:Real.log 2 ≤ 1:= by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)]
private theorem bits_le {b:ℝ} (hb:0 ≤ b)
    (h:(Fintype.card U:ℝ) ≤ Real.exp (Real.log 2 * b)) :
    bits U ≤ b:= by
  rcases isEmpty_or_nonempty U with _|_
  · rwa [bits_subsingleton]
  rw [bits_eq,Real.logb,div_le_iff₀ (Real.log_pos (by norm_num)),mul_comm]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h
private theorem card_bits [Nonempty U] :
    Real.exp (Real.log 2 * bits U) = (Fintype.card U:ℝ):= by
  rw [bits_eq,Real.logb,mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',Real.exp_log]
  positivity
private theorem bits_increase [Nonempty V] {d:ℝ} (hd:0 ≤ d)
    (h:(Fintype.card U:ℝ) ≤ Fintype.card V * Real.exp d) :
    bits U ≤ bits V + 2 * d:= by
  apply bits_le (add_nonneg (bits_nonneg V) (by positivity))
  rw [mul_add,Real.exp_add,card_bits]
  refine h.trans ?_
  gcongr
  linarith only [mul_le_mul_of_nonneg_right log2_lb hd]
private theorem bits_mono [Nonempty V] (h:Fintype.card U ≤ Fintype.card V) :
    bits U ≤ bits V:= by
  apply bits_le (bits_nonneg _)
  simpa [card_bits] using h
private theorem bits_pow {n:ℕ} (h:Fintype.card U ≤ 2 ^ n) :
    bits U ≤ n:= by
  apply bits_le (by positivity)
  rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  exact_mod_cast h
end
private theorem choose_scale {n k:ℕ} {δ:ℝ} (hδ:0 ≤ δ)
    (hn:(n:ℝ) ≤ k * Real.exp δ) (d:ℕ) :
    ((n+d).choose d:ℝ) ≤ (k+d).choose d * Real.exp (d * δ):= by
  have hs (i:ℕ) :
      ((n+1).ascFactorial i:ℝ) ≤ (k+1).ascFactorial i * Real.exp (i * δ):= by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_succ,
        add_mul _ _ δ,one_mul,Real.exp_add]
      refine (mul_le_mul (b:= (k + 1 + i:ℝ) * Real.exp δ) ?_ ih
        (by positivity) (by positivity)).trans ?_
      · linarith only [hn,mul_le_mul_of_nonneg_left (Real.one_le_exp hδ)
          (by positivity:0 ≤ (i:ℝ) + 1)]
      · exact le_of_eq (by ring)
  specialize hs d
  simp only [Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_assoc] at hs
  exact le_of_mul_le_mul_left hs (by positivity)
theorem eventually_env (Y:Type) [Fintype Y] :
    ∀ᶠ L in atTop,∀ p:Pace L,bits (Env p Y) ≤ bits (SlowMono p Y) + 1:= by
  filter_upwards [tendsto_m.eventually (eventually_ge_atTop (6 * Fintype.card Y))]
    with L hL p
  let a:ℝ:= m L
  have ha:1 ≤ a:= by unfold a; exact_mod_cast m_pos L
  have ha':0 < a:= by positivity
  let δ:= 3 / a ^ 99
  have hd:0 ≤ δ:= by unfold δ; positivity
  rw [Env,SlowMono,Tensor.bits_pi,Tensor.bits_pi]
  have hs (i:Samples L):bits (Simplex Y ((cMask p Y).total i)) ≤
      bits (Simplex Y (slowLen p i)) + 2 * (Fintype.card Y * δ):= by
    apply bits_increase (by positivity)
    rw [Simplex.card,Simplex.card]
    apply choose_scale hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (by positivity))
    simp only [cMask,slowLen,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    change a^100 * _ + 3 * a * _ ≤ a^100 * _ * (3 / a^99 + 1)
    exact le_of_eq (by field_simp; ring)
  refine (Finset.sum_le_sum (fun i _ ↦ hs i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  gcongr
  have hn:6 * (Fintype.card Y:ℝ) ≤ a:= by unfold a; exact_mod_cast hL
  unfold δ
  field_simp
  change a * _ * _ * _ ≤ _
  refine le_trans ?_ (pow_le_pow_right₀ ha (by decide:2 ≤ 99))
  linarith only [mul_le_mul_of_nonneg_left hn ha'.le]
theorem spare_mul (L:ℕ):(spare L:ℝ) * lam L ^ 30 = 1:= by
  simp only [spare,lam,Nat.cast_pow,Nat.cast_ofNat,inv_pow]
  exact mul_inv_cancel₀ (by positivity)
theorem track_bits (h:t.Good L) :
    bits (t.Tracks L) ≤ bits (t.Code L) + 4:= by
  have hl:= lam_pos L
  have hs:bits t.P ≤ bits t.Start + 2 * lam L ^ 50:= by
    refine bits_increase (by positivity) (h.full.trans ?_)
    rw [add_comm]
    gcongr
    exact Real.add_one_le_exp _
  rw [Code,wire,← bits_congr (Fintype.equivFin _),Tracks,Origins,
    Tensor.bits_pi,Tensor.bits_pi]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Track,bits_prod]
  have h30:= pow_le_pow_of_le_one hl.le (lam_le_one L) (by decide:30 ≤ 50)
  have he:(copies L:ℝ) * lam L^50 ≤ 2:= by
    refine (mul_le_mul_of_nonneg_left h30 (by positivity)).trans ?_
    rw [copies,Nat.cast_add,Nat.cast_one,add_mul,spare_mul]
    linarith only [pow_le_one₀ (n:= 30) hl.le (lam_le_one L)]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (copies L)),he]
theorem bits_split (t:Tiles) (L:ℕ) :
    bits (t.Tracks L) = bits t.Track + bits (t.Rest L):= by
  rw [bits_congr (t.expose (L:= L) ⟨0,Nat.succ_pos _⟩),bits_prod]
theorem eventually_bend :
    ∀ᶠ L in atTop,∀ t:Tiles,t.Good L →
      bend L * bits t.D ≤ 1 ∧ bend L * bits t.Track ≤ 1 + R L:= by
  filter_upwards [(bend_small 40).eventually (ge_mem_nhds zero_lt_one)] with L hL t h
  have hc:= mul_le_mul_of_nonneg_left (bits_pow h.coarse) (bend_nonneg L)
  rw [Nat.cast_mul,Nat.cast_pow,mul_comm (m L:ℝ),← mul_assoc] at hc
  refine ⟨hc.trans hL,?_⟩
  rw [Track,bits_prod,mul_add,← bend_mul_H]
  exact add_le_add (hc.trans hL)
    (mul_le_mul_of_nonneg_left (bits_pow h.payload) (bend_nonneg L))
theorem eventually_broadcast :
    ∀ᶠ L in atTop,1000 + 41 * bits (Rep L) ≤ (L:ℝ) ^ 10 ∧
      (L:ℝ) ^ 10 ≤ R L:= by
  filter_upwards [eventually_ge_atTop 10] with L hL
  have h:bits (Rep L) ≤ ((L^2 * 30 + 1:ℕ):ℝ):= by
    apply bits_pow
    rw [Fintype.card_fin,copies,spare,← pow_mul,pow_succ _ (_*30)]
    rw [mul_two]; gcongr; exact Nat.one_le_pow _ _ (by decide)
  push_cast at h
  have hl:(10:ℝ) ≤ L:= by exact_mod_cast hL
  rw [R,Nat.cast_pow]
  refine ⟨?_,pow_le_pow_right₀ (by linarith) (by decide)⟩
  have he:(L:ℝ)^2 * 10^8 ≤ (L:ℝ)^2 * L^8:= by gcongr
  linarith only [h,he,one_le_pow₀ (n:= 2) (show (1:ℝ) ≤ L by linarith)]
private theorem bits_receipt {U V:Type} [Fintype U] [Fintype V] [Nonempty V] {w:ℝ}
    (hw:0 ≤ w) (hv:Real.exp w ≤ Fintype.card V)
    (hu:(Fintype.card U:ℝ) ≤ Real.exp (-w) * Fintype.card V) :
    bits U ≤ bits V - w:= by
  rw [← card_bits,Real.exp_le_exp] at hv
  apply bits_le (sub_nonneg.mpr <| hv.trans
    (mul_le_of_le_one_left (bits_nonneg _) log2_ub))
  rw [mul_sub,sub_eq_add_neg,add_comm,Real.exp_add,card_bits]
  refine hu.trans ?_
  gcongr
  exact mul_le_of_le_one_left hw log2_ub
theorem rank_bits [NeZero (M p)] {D:Type} [Fintype D]
    (hM:Real.exp (100 * R L) ≤ M p)
    (hD:(Fintype.card D:ℝ) ≤
      Real.exp (-100 * (R L:ℝ)) * Fintype.card (t.GateIdx p Y)) :
    bits D ≤ bits (K₀ p Y) + (bits (t.Head p) + bits t.Track) - 100 * R L:= by
  rw [neg_mul] at hD
  have hv:M p ≤ Fintype.card (t.GateIdx p Y):= by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
    exact (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
      ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))
  rw [← bits_prod,← bits_prod]
  exact bits_receipt (by positivity) (hM.trans (by exact_mod_cast hv)) hD
private theorem K_bits' {U V W:Type} [Fintype U] [Fintype V] [Fintype W] [Nonempty U]
    (h:Fintype.card U ≤ Fintype.card (V × W)) :
    bits U ≤ bits V + bits W:= by
  obtain ⟨v,w⟩:= Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le h) |>.some
  have:Nonempty V:= ⟨v⟩
  have:Nonempty W:= ⟨w⟩
  rw [← bits_prod]
  exact bits_mono h
theorem passive
    (WA WB AB BC:Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]
    {cost size:ℝ}
    (hs:2 * cost ≤ size)
    (h:(19 + 1.11 * bend L) * bits WA + 20 * bits WB + bits AB + 20 * bits BC +
      41 * bits (Rep L) ≤ cost) :
    Passive L (tmul (meshTensor WA WB AB BC) (broadcast (Rep L))) size cost:= by
  apply ((passive_mesh ..).prod (passive_mesh L Unit (Rep L) (Rep L) (Rep L))).mono
  · rw [bits_subsingleton Unit]
    linarith only [h,hs,bits_nonneg WA,bits_nonneg WB,bits_nonneg BC,bits_nonneg (Rep L),
      mul_nonneg (bend_nonneg L) (bits_nonneg WA)]
  · rw [bits_subsingleton Unit]
    linarith only [h]
public def pot (t:Tiles) (p:Pace L) (Y:Type) [Fintype Y] :=
  40 * bits (t.Code L) + 21 * (bits (t.Head p) + bits (SlowMono p Y))
public def packet (p:Pace L):= bits (S₀ p) + 20 * bits (S₁ p)
theorem pot_eq (t:Tiles) (p:Pace L) (Y:Type) [Fintype Y] [NeZero (M p)] :
    ((t.bundle p).shape p Y).gather = pot t p Y:= by
  change 20 * bits (t.Code L) + bits (SlowMono p Y × t.Head p) +
    20 * bits (SlowMono p Y × t.Head p × t.Code L) = _
  simp only [bits_prod,pot]
  ring
theorem packet_eq (p:Pace L) (s:ℕ) :
    (scalarShape p s).gather = packet p:= by
  change 20 * bits Unit + bits (S₀ p) + 20 * bits (S₁ p) = _
  rw [bits_subsingleton Unit,mul_zero,zero_add,packet]
private theorem small_bits {U:Pace L→ Type} [∀ p,Fintype (U p)]
    (h:Sublight (fun p ↦ (Fintype.card (U p):ℝ))) :
    ∀ᶠ p in fast L,bits (U p) ≤ p.light / 1000:= by
  filter_upwards [h.bound (show (0:ℝ) < 1/2000 by norm_num)] with p hp
  have:= p.light_pos
  apply bits_le (by positivity)
  refine hp.trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right log2_lb this.le]
theorem eventually_small_costs (t:Tiles) (L:ℕ) (Y:Type) [Fintype Y] :
    ∀ᶠ p in fast L,∀ [NeZero (M p)],
      2 * regularCost p Y (t.bundle p) ≤ p.light ∧
      ∀ s,2 * thinCost p s Y (t.bundle p) ≤ p.light:= by
  filter_upwards [small_bits (t.sublight_head L),small_bits (slowMono_sublight Y L),
    small_bits (scalar_A_sublight L 0),small_bits (scalar_C_sublight L 0),
    (tendsto_light L).eventually (eventually_ge_atTop (1000 * bits (t.Code L))),
    (tendsto_light L).eventually (eventually_ge_atTop (1000 * (L:ℝ)^10))]
    with p hd hs ha hc hw hl _
  change bits (S₀ p) ≤ _ at ha
  change bits (S₁ p) ≤ _ at hc
  simp only [regularCost,thinCost,pot_eq,packet_eq,packet,pot,forall_const]
  constructor <;> linarith [p.light_pos,Nat.cast_nonneg (α:= ℝ) (R L)]
theorem eventually_allowance (Y:Type) [Fintype Y] :
    ∀ᶠ L in atTop,∀ t:Tiles,t.Good L→ ∀ᶠ p in fast L,∀ [NeZero (M p)],
      ∀ s,Allowance t p Y s:= by
  filter_upwards [eventually_env Y,eventually_bend,eventually_broadcast]
    with L hE hB hc t ht
  obtain ⟨hc,hr⟩:= hc
  obtain ⟨hd,hp⟩:= hB t ht
  filter_upwards [eventually_small_costs t L Y,
    (tendsto_natCast_atTop_atTop.comp (tendsto_M L)).eventually
      (eventually_ge_atTop (Real.exp (100 * R L)))]
    with p hs hM _ s
  have hw:= track_bits ht
  have hx:= bits_split t L
  constructor
  · apply passive _ _ _ _ hs.1
    simp only [regWB,regAB,regBC,Deck,regularCost,pot_eq,pot,bits_prod]
    linarith only [hc,hE p,hd,hw,hx,(show bits t.Track = _ from bits_prod t.D t.P)]
  · intro D _ hD
    apply passive _ _ _ _ (hs.2 s)
    rw [thinCost,pot_eq,pot,packet_eq,packet,bits_prod (K₁ p Y),bits_prod (t.Head p)]
    linarith only [hc,hr,hE p,hp,hw,hx,rank_bits hM hD,
      K_bits' (card_K₀ p Y),K_bits' (card_K₁ p Y),Nat.cast_nonneg (α:= ℝ) (R L)]
theorem eventually_small (t:Tiles) (L:ℕ) :
    ∀ᶠ p in fast L,∀ [NeZero (M p)],(t.bundle p).Small p:= by
  filter_upwards [((t.sublight_head L).mul (Sublight.const (Fintype.card (t.Code L)))).bound
    (show (0:ℝ) < 1/100 by norm_num)] with p hp _
  rwa [Bundle.Small,div_eq_inv_mul,← one_div]
end OAT.CurvePeriods.Bridge
end
end
end

-- CurvePeriods.Bridge.Tracking
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAT.MvPolynomialNorm
variable {L:ℕ} {p:Pace L} {σ:qbar →+* ℂ}
public def digits (p:Pace L):ℝ:= (m L:ℝ) ^ 30 * p.N
section
variable {U V W X:Type} [Fintype U] [Fintype V] [Fintype W] [Fintype X]
public structure TracksAt (p:Pace L) (σ:qbar →+* ℂ) (h:ℝ) (d:qbar)
    (A:Matrix U V (ArithPoly L)) (B:Matrix U V (Poly L)):Prop where
  budget:Budget h d A
  precise:Matrix.Precise (digits p) h (A.map (map σ)) B
namespace TracksAt
variable {A:Matrix U V (ArithPoly L)} {B:Matrix U V (Poly L)}
  {h h':ℝ} {d d':qbar}
theorem exactView (ha:Budget h d A) :
    TracksAt p σ h d A (A.map (map σ)) :=
  ⟨ha,.refl (ha.house σ)⟩
theorem fromBudget (ha:Budget h d A) (hh:0 ≤ h)
    (he:‖A.map (map σ) - B‖ ≤ gateError p) :
    TracksAt p σ (h + 2) d A B:= by
  refine ⟨ha.mono (by linarith),.of_error (by unfold digits; positivity) (ha.house σ)
    (he.trans (Real.exp_le_exp.mpr ?_))⟩
  unfold digits; linarith
theorem mono (ha:TracksAt p σ h d A B) (hh:h ≤ h') :
    TracksAt p σ h' d A B:= ⟨ha.budget.mono hh,ha.precise.mono hh⟩
theorem one [DecidableEq U] :
    TracksAt p σ 0 1 (1:Matrix U U (ArithPoly L)) 1:= by
  refine ⟨.one,?_⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact .one
theorem mul {A':Matrix V W (ArithPoly L)} {B':Matrix V W (Poly L)}
    (ha:TracksAt p σ h d A B) (ha':TracksAt p σ h' d' A' B') :
    TracksAt p σ (h+h') (d*d') (A * A') (B * B'):= by
  refine ⟨ha.budget.mul ha'.budget,?_⟩
  rw [Matrix.map_mul]
  exact ha.precise.mul ha'.precise
theorem kr {A':Matrix W X (ArithPoly L)} {B':Matrix W X (Poly L)}
    (ha:TracksAt p σ h d A B) (ha':TracksAt p σ h' d' A' B') :
    TracksAt p σ (h+h') (d*d') (A ⊗ₖ A') (B ⊗ₖ B'):= by
  refine ⟨ha.budget.kronecker ha'.budget,?_⟩
  rw [mapMat_kronecker]
  exact ha.precise.kronecker ha'.precise
theorem sub (ha:TracksAt p σ h d A B) (u:W→ U) {v:X→ V} (hv:Function.Injective v) :
    TracksAt p σ h d (A.submatrix u v) (B.submatrix u v) :=
  ⟨ha.budget.submatrix u hv,ha.precise.submatrix u hv⟩
theorem diag [DecidableEq W] {A:W→ Matrix U V (ArithPoly L)} {B:W→ Matrix U V (Poly L)}
    (hh:0 ≤ h) (ha:∀ i,TracksAt p σ h 1 (A i) (B i)) :
    TracksAt p σ h 1 (Matrix.blockDiagonal A) (Matrix.blockDiagonal B):= by
  refine ⟨.blockDiagonal (Den.one.mono hh) (fun i ↦ (ha i).budget),?_⟩
  rw [Matrix.blockDiagonal_map _ _ (map_zero _)]
  exact .blockDiagonal fun i ↦ (ha i).precise
theorem sum {A:W→ Matrix U V (ArithPoly L)} {B:W→ Matrix U V (Poly L)}
    (ha:∀ i,TracksAt p σ h d (A i) (B i)) (hd:Den h' d)
    (hw:(Fintype.card W:ℝ) * Real.exp h ≤ Real.exp h') :
    TracksAt p σ h' d (∑ i,A i) (∑ i,B i):= by
  refine ⟨.sum hd (fun i _ ↦ (ha i).budget) (by simpa),?_⟩
  rw [mapMat_sum]
  refine .sum (f:= fun _ ↦ h) (fun i _ ↦ (ha i).precise) ?_
  simpa
end TracksAt
end
variable {t:Tiles} {n Y:Type} [Fintype n] [Fintype Y] [DecidableEq Y] {e:n ↪ Lane L} {s:ℕ}
public structure FeeOK (p:Pace L) (Y:Type) [Fintype Y] (e:n ↪ Lane L) (s:ℕ):Prop where
  toll (ω:Offsets L s):‖Bridge.toll ℂ p Y e ω‖ ≤ Real.exp p.light
  rep:(Fintype.card (Rep L):ℝ) ≤ Real.exp p.light
theorem eventually_fee (Y:Type) [Fintype Y] (e:n ↪ Lane L) (s:ℕ) :
    ∀ᶠ p in fast L,FeeOK p Y e s:= by
  filter_upwards [eventually_all.mpr (fun ω:Offsets L s ↦
    ((light_aMask L Y).shift (slip (R:= ℂ) e ω)).bound_one),
    (Sublight.const (Fintype.card (Rep L))).bound_one] with p ht hc
  exact ⟨ht,hc⟩
omit [DecidableEq Y] in
theorem FeeOK.tracks (h:FeeOK p Y e s) (ω:Offsets L s) :
    TracksAt p σ p.light 1 (Bridge.toll qbar p Y e ω) (Bridge.toll ℂ p Y e ω):= by
  rw [← toll_map _ _ _ _ σ]
  refine .exactView ⟨Den.one.mono p.light_pos.le,clears_one.mpr ?_,fun τ ↦ ?_⟩
  · rw [← toll_map _ _ _ _ (Int.castRingHom qbar)]
    intro i j
    apply mem_ints.mpr
    intro a
    rw [Matrix.map_apply,coeff_map_apply]
    exact isIntegral_algebraMap
  · rw [toll_map]
    exact h.toll ω
open TracksAt
theorem tracks_twist (t:Tiles) (p:Pace L) (Y:Type) [Fintype Y] [DecidableEq Y] (j:Rep L) :
    TracksAt p σ 0 1 (twist t p Y j (ArithPoly L)) (twist t p Y j (Poly L)):= by
  have h:TracksAt p σ (0 + (0 + 0)) (1 * (1 * 1))
      (twist t p Y j (ArithPoly L)) (twist t p Y j (Poly L)) :=
    one.kr (((one.sub _ (t.swap p).injective).kr one).sub _ (t.layer p j).injective)
  simpa using h
omit [DecidableEq Y] in
theorem tracks_play {A:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (ArithPoly L)} {B:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)} {h d}
    (ha:TracksAt p σ h d A B) (j:Rep L) :
    TracksAt p σ h d (play j A) (play j B):= by
  rw [← add_zero h,← mul_one d]
  exact (ha.kr one).sub _ (activeSplit j).injective
public def knob (p:Pace L):= 10 * p.light
theorem knob_nonneg (p:Pace L):0 ≤ knob p :=
  mul_nonneg (by norm_num) p.light_pos.le
public structure Runs (σ:qbar →+* ℂ) (S:(Script t p Y s (ArithPoly L))) (T:(Script t p Y s (Poly L))):Prop where
  send:TracksAt p σ (knob p) 1 S.send T.send
  read:TracksAt p σ (knob p) 1 S.read T.read
  pre x:TracksAt p σ (knob p) 1 (S.pre x) (T.pre x)
  exit x:TracksAt p σ (knob p) 1 (S.exit x) (T.exit x)
  follow j b:TracksAt p σ (knob p) 1 (S.follow j b) (T.follow j b)
  act b x:TracksAt p σ (knob p) 1 (S.act b x) (T.act b x)
public def Script.atPlace (S:(Script t p Y s (ArithPoly L))) (σ:qbar →+* ℂ):(Script t p Y s (Poly L)) where
  send:= S.send.map (MvPolynomial.map σ)
  read:= S.read.map (MvPolynomial.map σ)
  pre x:= (S.pre x).map (MvPolynomial.map σ)
  exit x:= (S.exit x).map (MvPolynomial.map σ)
  follow j b:= (S.follow j b).map (MvPolynomial.map σ)
  act b x:= (S.act b x).map (MvPolynomial.map σ)
namespace Runs
variable {S:Script t p Y s (ArithPoly L)} {T:Script t p Y s (Poly L)}
omit [DecidableEq Y] in
theorem place (H:Runs σ S T) (τ:qbar →+* ℂ):Runs τ S (S.atPlace τ) where
  send:= .exactView H.send.budget
  read:= .exactView H.read.budget
  pre x:= .exactView (H.pre x).budget
  exit x:= .exactView (H.exit x).budget
  follow j b:= .exactView (H.follow j b).budget
  act b x:= .exactView (H.act b x).budget
theorem feed (H:Runs σ S T):TracksAt p σ (knob p) 1 S.feed T.feed:= by
  rw [show knob p = 0 + (0 + knob p) by simp,show (1:qbar) = 1 * (1 * 1) by simp]
  exact one.kr (one.kr H.send)
theorem drain (H:Runs σ S T):TracksAt p σ (knob p) 1 S.drain T.drain:= by
  rw [show knob p = 0 + (0 + knob p) by simp,show (1:qbar) = 1 * (1 * 1) by simp]
  exact one.kr (one.kr H.read)
theorem playOne (H:Runs σ S T) (hfee:FeeOK p Y e s)
    {A:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (ArithPoly L)} {B:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)} {h d}
    (ha:TracksAt p σ h d A B) (j:Rep L) (b:(Call t p Y s)) :
    TracksAt p σ (h + 61 * p.light) d (S.playOne e A j b) (T.playOne e B j b):= by
  rw [show h + 61 * p.light =
      (knob p + 0 + knob p) + ((knob p + (p.light + knob p)) + h) + knob p + knob p by
      unfold knob; ring,
    show d = (1*1*1) * ((1*(1*1))*d) * 1 * 1 by simp]
  refine .mul (.mul (.mul ?_ (.mul ?_ (tracks_play ha j))) ?_) H.feed
  · exact .mul (H.drain.mul (tracks_twist ..)) (.diag (knob_nonneg p) (fun _ ↦ H.exit _))
  · exact .mul (.diag (knob_nonneg p) (fun _ ↦ H.act ..))
      ((hfee.tracks _).kr (H.follow ..))
  · exact .diag (knob_nonneg p) (fun _ ↦ H.pre _)
end Runs
public def tally (p:Pace L):= gateBudget p + 100 * p.light
theorem Runs.playAll {S:(Script t p Y s (ArithPoly L))} {T:(Script t p Y s (Poly L))}
    (H:Runs σ S T) (hfee:FeeOK p Y e s)
    {A:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (ArithPoly L)} {B:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)} {d}
    (ha:Budget (gateBudget p) d A) (he:‖A.map (map σ) - B‖ ≤ gateError p)
    (b:(Call t p Y s)) :
    TracksAt p σ (tally p) d (S.playAll e A b) (T.playAll e B b):= by
  have h0:0 ≤ gateBudget p:= by unfold gateBudget; positivity
  refine .sum (fun j ↦ H.playOne hfee (.fromBudget ha h0 he) j b)
    (ha.den.mono ?_) ?_
  · unfold tally; linarith only [p.light_ge_one]
  · refine (mul_le_mul_of_nonneg_right hfee.rep (by positivity)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp,tally]
    linarith only [p.light_ge_one]
end OAT.CurvePeriods.Bridge
end
end
end

-- CurvePeriods.Bridge.Tune
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAT.MvPolynomialNorm
variable {L:ℕ} {p:Pace L}
open Clock
open Real (exp)
theorem tune_poly {V:Type} (x:MvPolynomial V ℂ) {ε:ℝ} (hε:0 < ε) :
    ∃ y:MvPolynomial V qbar,y ∈ ints V ∧
      ‖map (algebraMap qbar ℂ) y - x‖ ≤ x.support.card * ε ∧
      (∀ σ:qbar →+* ℂ,‖map σ y‖ ≤ ‖x‖ + x.support.card * 2) ∧
      (x = 0→ y = 0):= by
  classical
  choose f he hi hb using fun d ↦ tuneRoot (coeff d x) hε
  refine ⟨∑ d ∈ x.support,monomial d (f d),sum_mem ?_,?_,?_,?_⟩
  · intro d _
    apply mem_ints.mpr
    intro a
    rw [coeff_monomial_apply]
    split
    · exact hi d
    · exact isIntegral_zero
  · rw [map_sum]
    conv_lhs => arg 1; rhs; rw [x.as_sum]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [map_monomial,← map_sub,norm_monomial]
    exact he d
  · intro σ
    rw [map_sum]
    refine (norm_sum_le ..).trans ?_
    rw [norm_eq_sum x,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [map_monomial,norm_monomial]
    exact hb d σ
  · rintro rfl
    simp
public def sparse (p:Pace L):Prop :=
  ∀ x:(Poly L),x.totalDegree ≤ 2*p.N→ (x.support.card:ℝ) ≤ exp p.light
theorem eventually_sparse (L:ℕ) :
    ∀ᶠ p in fast L,sparse p:= by
  filter_upwards [((((Sublight.const 2).mul (N_sublight L)).add (Sublight.const 1)).pow
    (Fintype.card (Vars L))).bound_one] with p hp x hx
  refine le_trans ?_ hp
  exact_mod_cast (x.card_support_le.trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ hx) _))
section
variable {U V:Type} [Fintype U] [Fintype V]
public structure Tunable (p:Pace L) (B:Matrix U V (Poly L)):Prop where
  small:‖B‖ ≤ exp (3*p.light)
  deg:∀ i j,(B i j).totalDegree ≤ 2*p.N
  width:(Fintype.card V:ℝ) ≤ exp p.light
namespace Tunable
variable {B:Matrix U V (Poly L)}
theorem approx (hb:Tunable p B) (hp:sparse p) {ε:ℝ} (hε:0 < ε) :
    ∃ A:Matrix U V (ArithPoly L),Budget (5*p.light) 1 A ∧
      ‖A.map (map (algebraMap qbar ℂ)) - B‖ ≤ ε ∧ (∀ i j,B i j = 0→ A i j = 0):= by
  let δ:= ε / exp p.light / exp p.light
  have hd:0 < δ:= by unfold δ; positivity
  choose a hi he hs hz using fun i j ↦ tune_poly (B i j) hd
  have hl:= p.light_ge_one
  refine ⟨Matrix.of a,⟨Den.one.mono (by positivity),clears_one.mpr hi,?_⟩,?_,hz⟩
  · intro τ
    refine (Matrix.opNorm_le_iff (by positivity)).mpr (fun i ↦ ?_)
    have h (j):‖map τ (a i j)‖ ≤ ‖B i j‖ + exp p.light * 2:= by
      refine (hs i j τ).trans ?_
      gcongr
      exact hp _ (hb.deg i j)
    refine (Finset.sum_le_sum (fun j _ ↦ h j)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    refine (add_le_add ((B.row_le_opNorm i).trans hb.small)
      (mul_le_mul_of_nonneg_right hb.width (by positivity))).trans ?_
    rw [← mul_assoc,← Real.exp_add,show 5*p.light = 3*p.light + 2*p.light by ring,
      Real.exp_add (3*p.light)]
    have hu:3 ≤ exp (2*p.light):= by linarith [Real.add_one_le_exp (2*p.light)]
    linarith only [Real.exp_le_exp.mpr (show p.light + p.light ≤ 3*p.light by linarith),
      mul_le_mul_of_nonneg_left hu (Real.exp_pos (3*p.light)).le]
  · refine (Matrix.opNorm_le_card (c:= exp p.light * δ) (by positivity)
      (fun i j ↦ (he i j).trans (mul_le_mul_of_nonneg_right (hp _ (hb.deg i j)) hd.le))).trans ?_
    refine (mul_le_mul_of_nonneg_right hb.width (by positivity)).trans ?_
    unfold δ
    exact le_of_eq (by field_simp)
theorem tune (hb:Tunable p B) (hp:sparse p) :
    ∃ A,TracksAt p (algebraMap qbar ℂ) (knob p) 1 A B ∧ (∀ i j,B i j = 0→ A i j = 0):= by
  have hl:= p.light_ge_one
  obtain ⟨A,h,e,z⟩:= hb.approx hp (ε:= gateError p) (Real.exp_pos _)
  exact ⟨A,(.mono (.fromBudget h (by positivity) e) (by unfold knob; linarith)),z⟩
theorem light (h:‖B‖ ≤ exp p.light) (hd:∀ i j,(B i j).totalDegree ≤ p.N)
    (hw:(Fintype.card V:ℝ) ≤ exp p.light):Tunable p B :=
  ⟨h.trans (Real.exp_le_exp.mpr (by linarith only [p.light_pos])),
    fun i j ↦ (hd i j).trans (by omega),hw⟩
theorem constant {B:Matrix U V ℂ} (h:‖B‖ ≤ exp p.light)
    (hw:(Fintype.card V:ℝ) ≤ exp p.light) :
    Tunable p (B.map C) :=
  light ((B.opNorm_map_le _ (fun x ↦ (norm_C x).le)).trans h) (by simp) hw
end Tunable
end
section
variable {Y:Type} [Fintype Y] {a b:StageClock L Y} {q:Samples L→ ℕ}
theorem clears_project {F:Matrix b.Idx a.Idx (ArithPoly L)} (h:Clears 1 F) (q:Samples L→ ℕ) :
    Clears 1 (project q F):= by
  let S:= ints (Vars L)
  let G:Matrix b.Idx a.Idx S:= Matrix.of fun i j ↦ ⟨F i j,clears_one.mp h i j⟩
  change Clears 1 (project q (G.map S.subtype))
  rw [project_map]
  exact clears_one.mpr (fun i j ↦ (project q G i j).property)
theorem Tunable.filtered {B:Matrix b.Idx a.Idx (Poly L)}
    (hb:Tunable p B) (hp:sparse p) (hc:projectCost a b ≤ exp p.light)
    (hf:Filtered q B) :
    ∃ A,TracksAt p (algebraMap qbar ℂ) (knob p) 1 A B ∧
      ∀ σ:qbar →+* ℂ,Filtered q (A.map (map σ)):= by
  obtain ⟨F,hF,he,-⟩:= hb.approx hp (ε:= gateError p / exp p.light)
    (by unfold gateError; positivity)
  have hl:= p.light_ge_one
  have hfg:Budget (p.light + 5*p.light) 1 (project q F):= by
    refine ⟨Den.one.mono (by positivity),clears_project hF.clears q,fun σ ↦ ?_⟩
    rw [← project_map,Real.exp_add]
    exact (norm_project ..).trans (mul_le_mul hc (hF.house σ) (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨project q F,.mono (.fromBudget hfg (by positivity) ?_)
    (by unfold knob; linarith),fun σ ↦ ?_⟩
  · rw [← project_map,← hf.project_eq,← project_sub]
    refine (norm_project ..).trans
      ((mul_le_mul hc he (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  · rw [← project_map]
    exact filtered_project ..
end
theorem LightMask.overhead {Y:Type} [Fintype Y] {k:Pace L→ StageClock L Y}
    (h:LightMask k) :
    Sublight (fun p ↦ (k p).overhead) :=
  h.card.mul (Sublight.const_pow h 2)
theorem LightMask.projectCost {Y:Type} [Fintype Y] {a b:Pace L→ StageClock L Y}
    (ha:LightMask a) (hb:LightMask b) :
    Sublight (fun p ↦ Clock.projectCost (a p) (b p)) :=
  ha.card.mul (hb.card.mul ((hb.overhead.mul ha.overhead).mul ha.overhead))
variable {t:Tiles} {n Y:Type} [Fintype n] [Fintype Y] [DecidableEq Y] {e:n ↪ Lane L} {s:ℕ}
variable {hi:Matrix n n ℂ}
namespace Script
public structure TunableScript (B:(Script t p Y s (Poly L))):Prop where
  send:Tunable p B.send
  read:Tunable p B.read
  pre x:Tunable p (B.pre x)
  exit x:Tunable p (B.exit x)
  follow j b:Tunable p (B.follow j b)
  act b x:Tunable p (B.act b x)
theorem TunableScript.tune {B:(Script t p Y s (Poly L))} {E:Exchange t p Y e s hi} (hb:B.TunableScript)
    (hl:B.Legal E) (hp:sparse p) (hc:projectCost (aMask p Y) (cMask p Y) ≤ exp p.light) :
    ∃ A:(Script t p Y s (ArithPoly L)),Runs (algebraMap qbar ℂ) A B ∧ ∀ σ,(A.atPlace σ).Legal E:= by
  obtain ⟨a,ha,-⟩:= hb.send.tune hp
  obtain ⟨b,hb',-⟩:= hb.read.tune hp
  choose c hc' _ using fun x ↦ (hb.pre x).tune hp
  choose d hd _ using fun x ↦ (hb.exit x).tune hp
  choose f hf hf' using fun j u ↦ (hb.follow j u).tune hp
  choose g hg hg' using fun u x ↦ (hb.act u x).filtered hp hc (hl.filtered ..)
  refine ⟨⟨a,b,c,d,f,g⟩,⟨ha,hb',hc',hd,hf,hg⟩,
    fun σ ↦ ⟨fun u x ↦ hg' u x σ,fun j u i k h ↦ hl.routed j u ?_⟩⟩
  intro he
  apply h
  change map σ (f j u i k) = _
  rw [hf' _ _ _ _ he,map_zero]
end Script
section
variable {U V W:Type} [Fintype V]
theorem op_mul [Fintype U] [Fintype W] {A:Matrix U V (Poly L)} {B:Matrix V W (Poly L)}
    {a b:ℝ} (ha:‖A‖ ≤ exp a) (hb:‖B‖ ≤ exp b) :
    ‖A * B‖ ≤ exp (a + b):= by
  rw [Real.exp_add]
  exact (Matrix.linfty_opNorm_mul ..).trans (mul_le_mul ha hb (norm_nonneg _) (Real.exp_pos _).le)
theorem degree_mul {A:Matrix U V (Poly L)} {B:Matrix V W (Poly L)} {a b:ℕ}
    (ha:∀ i j,(A i j).totalDegree ≤ a) (hb:∀ i j,(B i j).totalDegree ≤ b) (i j) :
    ((A * B) i j).totalDegree ≤ a + b :=
  (totalDegree_finsetSum ..).trans (Finset.sup_le (fun k _ ↦
    (totalDegree_mul ..).trans (add_le_add (ha i k) (hb k j))))
end
namespace Room
variable (h:Room p s) (o:Key p s) (d:SlowOps p Y)
theorem tunable_coat {G:StageGauge L Y}
    (ha:GaugeBound p (aMask p Y) G) (hc:GaugeBound p (cMask p Y) G)
    (hk:(aMask p Y).overhead ≤ exp p.light)
    (hw:(Fintype.card (K₀ p Y):ℝ) ≤ exp p.light) :
    Tunable p (h.coat o d G):= by
  refine ⟨?_,?_,hw⟩
  · rw [show 3*p.light = p.light + p.light + p.light by ring]
    exact op_mul (op_mul hc.norm_g ((norm_weyl ..).trans hk)) ha.norm_back
  · rw [show 2*p.N = (p.N + 0) + p.N by omega]
    refine degree_mul (degree_mul hc.deg_g ?_) ha.deg_back
    intro i j
    rw [knee,← weyl_map _ _ (C (R:= ℂ)),Matrix.map_apply,totalDegree_C]
end Room
theorem eventually_swing (Y:Type) [Fintype Y] (e:n ↪ Lane L) (s:ℕ) (hi:Matrix n n ℂ) :
    ∀ᶠ p in fast L,∀ (h:Room p s) o (d:SlowOps p Y),
      ‖h.swing e hi o d‖ ≤ exp (2*p.light):= by
  filter_upwards [(light_aMask L Y).overhead.bound_one,eventually_all.mpr
    (fun ω:Offsets L s ↦ ((light_aMask L Y).shift (jog e hi ω)).bound_one)]
    with p hk hj h o d
  rw [Room.swing,two_mul]
  exact op_mul ((norm_weyl ..).trans hk) (hj _)
theorem Exchange.norm_order (E:Exchange t p Y e s hi) (b:(Call t p Y s)) :
    ‖E.order b‖ ≤ 1 :=
  t.norm_order _ (E.scored b)
theorem Tiles.sublight_deck (t:Tiles) (L:ℕ) :
    Sublight (fun p:Pace L ↦ (Fintype.card (t.Deck p):ℝ)):= by
  exact ((t.sublight_head L).mul (Sublight.const (Fintype.card (t.Tracks L)))).congr
    fun p ↦ by simp [Deck]
theorem eventually_tune (Y:Type) [Fintype Y] [DecidableEq Y] (t:Tiles)
    (e:n ↪ Lane L) (s:ℕ) (hi:Matrix n n ℂ) :
    ∀ᶠ p in fast L,∀ (h:Room p s) (E:Exchange t p Y e s hi) (ξ:ℂ),‖ξ‖ = 1 →
      ∃ S,Runs (algebraMap qbar ℂ) S (E.blueprint h ξ) ∧ ∀ σ,(S.atPlace σ).Legal E:= by
  have ha:= light_aMask L Y
  have hc:= light_cMask L Y
  filter_upwards [eventually_sparse L,(ha.projectCost hc).bound_one,
    ha.card.bound_one,hc.card.bound_one,ha.overhead.bound_one,
    (t.sublight_deck L).bound_one,(Sublight.const (Fintype.card (t.Code L))).bound_one,
    (Sublight.const (Fintype.card (t.Tracks L))).bound_one,t.code_light L]
    with p hp hc wa wc hk wd ws wr hl h E ξ hξ
  refine Script.TunableScript.tune ?_ (E.legal h ξ) hp hc
  obtain ⟨hs,hr⟩:= hl ξ hξ
  refine ⟨.constant hs ws,.constant hr wr,
    fun x ↦ .light (E.boundsA x).norm_g (E.boundsA x).deg_g wa,
    fun x ↦ .light (E.boundsC x).norm_back (E.boundsC x).deg_back wc,
    fun j b ↦ .constant ?_ wd,
    fun b x ↦ h.tunable_coat _ _ (E.boundsA x) (E.boundsC x) hk wa⟩
  refine (t.norm_post _ (E.fault.trans ?_) (E.norm_order b)).trans (Real.one_le_exp p.light_pos.le)
  simp
end OAT.CurvePeriods.Bridge
end
end
end

-- CurvePeriods.Bridge.Assembly
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAT.MvPolynomialNorm
variable {L:ℕ} {p:Pace L}
open Real (exp)
public def saving (p:Pace L):ℝ:= copies L * (M p:ℝ)
public def request (p:Pace L):ℝ:= (m L:ℝ) ^ 20 * p.N
public structure Enough (p:Pace L):Prop where
  height:tally p ≤ lam L ^ 4 * p.N
  error :
    exp (tally p - digits p) + exp (22*p.light - saving p) ≤ exp (-request p)
private theorem exp_sum_le {a b c:ℝ} (ha:a ≤ c-1) (hb:b ≤ c-1) :
    exp a + exp b ≤ exp c:= by
  refine (add_le_add (Real.exp_le_exp.mpr ha) (Real.exp_le_exp.mpr hb)).trans ?_
  rw [← mul_two]
  calc
    _ ≤ exp (c-1) * exp 1:= by gcongr; linarith [Real.add_one_le_exp 1]
    _ = _:= by rw [← Real.exp_add,sub_add_cancel]
theorem eventually_enough :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,Enough p:= by
  filter_upwards [tendsto_m.eventually (eventually_ge_atTop 2),
    tendsto_lam.eventually (gt_mem_nhds zero_lt_one),
    (lam_small 30).eventually (ge_mem_nhds zero_lt_one)]
    with L hm hl h30
  have hl0:= lam_pos L
  have hd:0 < lam L ^ 4 - lam L ^ 6:= by
    exact sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hl0 hl (by decide))
  filter_upwards [M_eq L,((light_little L).const_mul_left 100).bound hd] with p hM hp
  have hn:(1:ℝ) ≤ p.N:= by exact_mod_cast p.N_pos
  have ht:tally p ≤ lam L ^ 4 * p.N:= by
    rw [tally,gateBudget,add_comm,← le_sub_iff_add_le,← sub_mul]
    simpa [Real.norm_eq_abs,abs_of_pos,p.light_pos] using hp
  have hx:tally p ≤ p.N :=
    ht.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hl0.le hl.le))
  have hs:digits p ≤ saving p:= by
    rw [digits,saving,hM,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_of_mul_le_mul_right _ (pow_pos hl0 10)
    rw [mul_assoc,← pow_add,copies,Nat.cast_add,Nat.cast_one,add_mul,spare_mul]
    rw [mul_comm]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one hl0.le hl.le (by decide)) (by positivity)).trans h30
  have hr:p.N ≤ request p :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast m_pos L))
  have he:2 ^ 10 * request p ≤ digits p:= by
    rw [digits,request,show 30 = 10+20 by rfl,pow_add,mul_assoc]
    gcongr
    exact_mod_cast hm
  refine ⟨ht,exp_sum_le ?_ ?_⟩ <;> linarith only [hx,hs,he,hr,hn,p.light_le]
variable {n Y τ:Type} [Fintype n] [Fintype Y] [DecidableEq Y]
  {hi:Matrix n n ℂ} {lo:τ→ Matrix n n ℂ} {views:(qbar →+* ℂ)→ τ→ Prop}
  {s:ℕ} {t:Tiles} {e:n ↪ Lane L}
namespace Exchange
variable (E:Exchange t p Y e s hi) (h:Room p s)
theorem amplified {ξ:ℂ} {S}
    (hs:Runs (algebraMap qbar ℂ) S (E.blueprint h ξ)) (b:Call t p Y s)
    (hw:‖h.swing e hi b.1 b.2.1‖ ≤ exp (2*p.light)) :
    ‖(E.blueprint h ξ).playAll e E.perfect b - E.response h ξ b (E.order b)‖ ≤
      exp (22*p.light - saving p):= by
  rw [E.perfect_all,norm_neg]
  rw [show 22*p.light - saving p =
    knob p + (2*p.light + -saving p) + knob p by unfold knob; ring,
    response,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  refine op_mul (op_mul hs.drain.precise.right ?_) hs.feed.precise.right
  rw [Real.exp_add]
  refine (Matrix.opNorm_kronecker_le ..).trans (mul_le_mul hw
    ((Matrix.opNorm_map_le _ _ (fun x ↦ (norm_C x).le)).trans ?_)
    (norm_nonneg _) (Real.exp_pos _).le)
  rw [saving,← mul_neg,Real.exp_nat_mul]
  exact t.norm_remnant E.fault (E.norm_order b) (Fin.last _)
variable [NeZero (M p)]
theorem bridgeStep (low:E.Low views lo) (henough:Enough p)
    (hfee:FeeOK p Y e s)
    (allow:Allowance t p Y s)
    (swing:∀ o (d:SlowOps p Y),‖h.swing e hi o d‖ ≤ exp (2*p.light))
    (tune:∀ ξ:ℂ,‖ξ‖ = 1 →
      ∃ S,Runs (algebraMap qbar ℂ) S (E.blueprint h ξ) ∧ ∀ σ,(S.atPlace σ).Legal E) :
    BridgeStep p s Y (t.bundle p) e views hi lo:= by
  refine ⟨E.path h,E.path_zero h,fun ξ hξ ↦ ?_⟩
  obtain ⟨d,hb⟩:= E.height
  obtain ⟨S,hs,hl⟩:= tune ξ hξ
  have high:= hs.playAll hfee hb (show ‖_ - E.perfect‖ ≤ _ from E.high)
  have ht:gateBudget p ≤ tally p :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) p.light_pos.le)
  have hd:= hb.den.mono (ht.trans henough.height)
  refine ⟨d,exportTensor (S.playAll e E.gate),hd.ne,hd.integral,hd.house,?_,?_,?_,?_⟩
  · intro i a
    rw [← coeff_C_mul,exportTensor]
    exact mem_ints.mp ((high _).budget.clears _ _) a
  · intro σ i
    rw [exportTensor,← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _)]
    exact (Matrix.entry_le_opNorm ..).trans (((high _).budget.mono henough.height).house σ)
  · intro i
    have hne:ξ ≠ 0:= by rintro rfl; simp at hξ
    rw [E.path_order h hne,exportTensor,exportTensor,
        ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _),← Matrix.sub_apply]
    exact (Matrix.entry_le_opNorm ..).trans
      ((norm_sub_le_norm_sub_add_norm_sub ..).trans
        ((add_le_add (high _).precise.error (E.amplified h hs _ (swing ..))).trans henough.error))
  · intro σ v hv
    obtain ⟨B,he,hm⟩:= (hl σ).low h allow (low σ v hv)
    refine ⟨_,hm,fun i ↦ ?_⟩
    rw [exportTensor,exportTensor,
        ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _),← Matrix.sub_apply]
    exact (Matrix.entry_le_opNorm ..).trans
      (((hs.place σ).playAll hfee hb he _).precise.error.trans
        ((le_add_of_nonneg_right (Real.exp_pos _).le).trans henough.error))
end Exchange
theorem SwapToBridge.assemblyStep:SwapToBridge:= by
  intro n τ Y _ _ _ views hi lo hswap
  filter_upwards [hswap,eventually_room,eventually_enough,eventually_allowance Y]
    with L hL hr he ha
  simp only [← Finset.mem_range]
  rw [eventually_all_finset]
  intro s hs
  rw [Finset.mem_range] at hs
  obtain ⟨t,ht,hx⟩:= hL s hs
  filter_upwards [hr,he,ha t ht,hx,
    eventually_all.mpr (fun e:n ↪ Lane L ↦ eventually_tune Y t e s hi),
    eventually_all.mpr (fun e:n ↪ Lane L ↦ eventually_swing Y e s hi),
    eventually_all.mpr (fun e:n ↪ Lane L ↦ eventually_fee Y e s),
    eventually_small t L,(tendsto_M L).eventually (eventually_gt_atTop 0)]
    with p room enough allow ex tune swing fee small hM
  have:NeZero (M p):= ⟨hM.ne'⟩
  refine ⟨t.bundle p,small,fun e ↦ ?_⟩
  obtain ⟨E,hE⟩:= ex e
  exact E.bridgeStep (room s hs) hE enough (fee e) (allow s)
    (swing e (room s hs)) (tune e (room s hs) E)
end OAT.CurvePeriods.Bridge
end
end
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  exact OAT.CurvePeriods.Bridge.SwapToBridge.assemblyStep
