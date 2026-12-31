import OMAStatements.S_mo_383070

open OMA.S_mo_383070

namespace OMA.M383070
universe u
variable {S : Type u} {L : Signature S} {A B : Alg L}

private theorem recEval {V : S → Type u} {v : ∀ s, V s → Option (A.car s)}
    {s : S} {t : Term L V s} {x : A.car s} (h : Eval A v t x) :
    ∃ D : List (Fact A), ∀ (B : Alg L) (p : ∀ r, A.car r → Option (B.car r)),
      (∀ d ∈ D, Respects p d) →
      ∃ z, p s x = some z ∧ Eval B (fun r i => (v r i).bind (p r)) t z := by
  classical
  induction h with
  | @var r i x hv =>
    refine ⟨[.point x], fun B p hp => ?_⟩
    obtain ⟨z, hz⟩ := hp (.point x) (by simp)
    exact ⟨z, hz, .var (by simpa [hv] using hz)⟩
  | @app o t x y ha hg ih =>
    choose D hD using ih
    refine ⟨.row o x y hg :: (List.ofFn D).flatten, fun B p hp => ?_⟩
    obtain ⟨a, b, hpa, hpb, hgr⟩ := hp (.row o x y hg) (by simp)
    refine ⟨b, hpb, .app (x := a) (fun i => ?_) hgr⟩
    obtain ⟨z, hz, ev⟩ := hD i B p fun d hd =>
      hp d (List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨D i, List.mem_ofFn.mpr ⟨i, rfl⟩, hd⟩))
    exact Option.some.inj (hz.symm.trans (hpa i)) ▸ ev
  | guard _ _ _ ia ib it =>
    obtain ⟨D₁, h₁⟩ := ia; obtain ⟨D₂, h₂⟩ := ib; obtain ⟨D₃, h₃⟩ := it
    refine ⟨D₁ ++ D₂ ++ D₃, fun B p hp => ?_⟩
    obtain ⟨a, hpa, ea⟩ := h₁ B p fun d hd => hp d (by simp [hd])
    obtain ⟨b, hpb, eb⟩ := h₂ B p fun d hd => hp d (by simp [hd])
    obtain ⟨c, hpc, ec⟩ := h₃ B p fun d hd => hp d (by simp [hd])
    exact ⟨c, hpc, .guard ea ((Option.some.inj (hpa.symm.trans hpb)).symm ▸ eb) ec⟩

private def evS {V : S → Type u} (v : ∀ s, V s → Option (A.car s)) :
    ∀ {s}, Term L V s → A.car s → Prop
  | _, .var i, z => v _ i = some z
  | _, .app o t, z => ∃ a, (∀ i, Eval A v (t i) (a i)) ∧ A.graph o a z
  | _, .guard a b t, z => ∃ w, Eval A v a w ∧ Eval A v b w ∧ Eval A v t z

private theorem ev_S {V : S → Type u} {v : ∀ s, V s → Option (A.car s)}
    {s : S} {t : Term L V s} {z : A.car s} : Eval A v t z → evS v t z
  | .var h => h
  | .app ha hg => ⟨_, ha, hg⟩
  | .guard ha hb ht => ⟨_, ha, hb, ht⟩

private def addG {s : S} (t : Term L A.car s) : Fact A → Term L A.car s
  | .point x => .guard (.var x) (.var x) t
  | .row o x y _ => .guard (.app o fun i => .var (x i)) (.var y) t

private theorem evDiag {s : S} (x : A.car s) (D : List (Fact A))
    (p : ∀ r, A.car r → Option (B.car r)) (z : B.car s) :
    Eval B p (D.foldr (fun d t => addG t d) (.var x)) z ↔
      (∀ d ∈ D, Respects p d) ∧ p s x = some z := by
  induction D with
  | nil =>
    simp only [List.foldr_nil, List.not_mem_nil, false_implies, implies_true, true_and]
    exact ⟨fun | .var h => h, .var⟩
  | cons d D ih =>
    have hG : ∀ t, Eval B p (addG t d) z ↔ Respects p d ∧ Eval B p t z := fun t => by
      cases d with
      | point u =>
        exact ⟨fun e => by obtain ⟨_, h, _, ht⟩ := ev_S e; exact ⟨⟨_, ev_S h⟩, ht⟩,
          fun ⟨⟨_, h⟩, ht⟩ => .guard (.var h) (.var h) ht⟩
      | row o u y _ =>
        exact ⟨fun e => by
            obtain ⟨_, h₁, h₂, ht⟩ := ev_S e; obtain ⟨a, ha, hg⟩ := ev_S h₁
            exact ⟨⟨a, _, fun i => ev_S (ha i), ev_S h₂, hg⟩, ht⟩,
          fun ⟨⟨_, _, ha, hb, hg⟩, ht⟩ => .guard (.app (fun i => .var (ha i)) hg) (.var hb) ht⟩
    simp only [List.foldr_cons, hG, ih, List.mem_cons, forall_eq_or_imp, and_assoc]

end OMA.M383070

open OMA.S_mo_383070 OMA.M383070 in
theorem OMA.solution : type_of% @OMA.S_mo_383070.main := by
  intro S C _ _ X
  constructor
  · rintro ⟨L, J, E, hE⟩
    refine ⟨L, J, fun A hA => (hE A).mpr fun e he v x y hx hy => ?_⟩
    by_contra hne
    obtain ⟨D₁, h₁⟩ := recEval hx; obtain ⟨D₂, h₂⟩ := recEval hy
    obtain ⟨B, hB, p, a, b, hp, ha, hb, hab⟩ := hA (D₁ ++ D₂) e.s x y hne
    obtain ⟨a', ha', ea⟩ := h₁ B p fun d hd => hp d (by simp [hd])
    obtain ⟨b', hb', eb⟩ := h₂ B p fun d hd => hp d (by simp [hd])
    exact hab ((Option.some.inj (ha.symm.trans ha')).trans
      (((hE B).mp hB e he _ _ _ ea eb).trans (Option.some.inj (hb'.symm.trans hb))))
  · rintro ⟨L, J, hJ⟩
    refine ⟨L, J, {e | ∀ B, Image J B → Satisfies B e}, fun A => ⟨fun hA e he => he A hA, fun hA => hJ A ?_⟩⟩
    classical
    intro D s x y hne
    by_contra hn
    have he : ∀ B, Image J B → Satisfies B ⟨A.car, s, D.foldr (fun d t => addG t d) (.var x), .var y⟩ := by
      intro B hB p a b ha hb
      obtain ⟨hp, hpa⟩ := (evDiag x D p a).mp ha
      cases hb with | var hpb => by_contra hab; exact hn ⟨B, hB, p, a, b, hp, hpa, hpb, hab⟩
    exact hne (hA _ he (fun _ a => some a) x y ((evDiag x D _ x).mpr ⟨fun d _ => by
      cases d with | point a => exact ⟨a, rfl⟩ | row _ a b h => exact ⟨a, b, fun _ => rfl, rfl, h⟩, rfl⟩) (.var rfl))
