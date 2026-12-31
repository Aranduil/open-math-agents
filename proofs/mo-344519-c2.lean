import OMAStatements.S_mo_344519_c2
open OMA.S_mo_344519_c2
open Subgroup
open scoped Pointwise

-- The argument uses the composition factors of finite quotients, as in
-- Adrien Le Boudec, Free abelian quotients of commensurators, arXiv:2609.35323,
-- Sections 2 and 4. Here we need only one integer, and we construct the
-- required pair of subgroups also when the lattice is nonuniform.
--
-- Assume simplicity. We may replace the lattice by a commensurable group
-- having a nonidentity edge fixator w. After passing to a finite cover we
-- can mark three edges e, f, w f and vary permutations on these edges
-- independently. Applying w on two of five sheets conjugates two subgroups
-- whose finite composition factors give different integers.
namespace TreeObstruction

variable {G : Type} [Group G] {A B D E : Subgroup G}

abbrev cj (g : G) (A : Subgroup G) := A.map (MulAut.conj g).toMonoidHom

lemma mem_cj {x g : G} : x ∈ cj g A ↔ g⁻¹ * x * g ∈ A := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    exact ⟨_,h,by simp [MulAut.conj_apply, mul_assoc]⟩

lemma cj_mul (g k : G) (A : Subgroup G) : cj (g*k) A = cj g (cj k A) := by
  ext
  simp only [mem_cj, mul_inv_rev, mul_assoc]

lemma cj_one (A : Subgroup G) : cj 1 A = A := by
  ext
  simp

lemma cj_eq {g : G} (h : g ∈ A) : cj g A = A := by
  ext
  rw [mem_cj, A.mul_mem_cancel_right h, A.mul_mem_cancel_left (A.inv_mem h)]

lemma comm_cj (h : A.Commensurable B) (g : G) : (cj g A).Commensurable (cj g B) := by
  unfold Commensurable cj
  rwa [relIndex_map_map_of_injective _ _ (MulAut.conj g).injective,
    relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]

lemma comm_le (h : B ≤ A) (h' : B.relIndex A ≠ 0) : B.Commensurable A :=
  ⟨h', by rw [relIndex_eq_one.mpr h]; decide⟩

lemma covers (A B : Subgroup G) :
    FiniteCosets (fun x => x ∈ A) (fun x => x ∈ A ∧ x ∈ B) ↔ B.relIndex A ≠ 0 := by
  classical
  rw [relIndex, ← finiteIndex_iff, finiteIndex_iff_finite_quotient]
  let q : A → A ⧸ B.subgroupOf A := QuotientGroup.mk
  constructor
  · rintro ⟨F,hF,hA,h⟩
    have := hF.to_subtype
    let p : F → A ⧸ B.subgroupOf A := fun y => q ⟨y.1,hA y.1 y.2⟩
    apply Finite.of_surjective p
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨y,hy,_,hb⟩ := h x x.2
    exact ⟨⟨y,hy⟩, QuotientGroup.eq.mpr hb⟩
  · intro h
    let p := Function.surjInv (show Function.Surjective q from QuotientGroup.mk_surjective)
    have hp : ∀ z, q (p z) = z := Function.surjInv_eq _
    refine ⟨Set.range (fun z => (p z).val), Set.finite_range _, ?_, ?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (p z).2
    · intro x hx
      let y : A := ⟨x,hx⟩
      exact ⟨_, ⟨q y,rfl⟩, A.mul_mem (A.inv_mem (p (q y)).2) hx, QuotientGroup.eq (a := p (q y)) (b := y) (s := B.subgroupOf A) |>.mp (hp (q y))⟩

lemma comm_iff (A : Subgroup G) (g : G) :
    InComm A g ↔ A.Commensurable (cj g A) := by
  unfold InComm
  dsimp only
  simp only [← mem_cj (A := A) (g := g)]
  rw [covers, show (fun x => x ∈ A ∧ x ∈ cj g A) =
    (fun x => x ∈ cj g A ∧ x ∈ A) from funext fun _ => propext and_comm, covers]
  exact and_comm

def Full (A C : Subgroup G) : Prop := ∀ g, g ∈ C ↔ A.Commensurable (cj g A)

lemma Full.le {C : Subgroup G} (h : Full A C) : A ≤ C :=
  fun g hg => (h g).mpr (by rw [cj_eq hg])

lemma Full.change {C : Subgroup G} (h : Full A C) (k : B.Commensurable A) :
    Full B C := fun g => (h g).trans
  ⟨fun t => k.trans (t.trans (comm_cj k.symm g)), fun t => k.symm.trans (t.trans (comm_cj k g))⟩

def liftS (A : Subgroup G) (K : Subgroup A) : Subgroup G := K.map A.subtype

lemma lift_le (K : Subgroup A) : liftS A K ≤ A := by
  rintro _ ⟨x,_,rfl⟩
  exact x.2

lemma mem_lift {K : Subgroup A} {x : G} (hx : x ∈ A) :
    x ∈ liftS A K ↔ (⟨x,hx⟩ : A) ∈ K := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro h
    exact ⟨_,h,rfl⟩

lemma lift_sub (K : Subgroup A) : (liftS A K).subgroupOf A = K := by
  exact comap_map_eq_self_of_injective A.subtype_injective K

lemma lift_idx (K : Subgroup A) : (liftS A K).relIndex A = K.index := by
  rw [relIndex, lift_sub]

structure NF (A B : Subgroup G) : Prop where
  le : B ≤ A
  norm : (B.subgroupOf A).Normal
  fin : B.relIndex A ≠ 0

lemma NF.conj (h : NF A B) {x y : G} (hx : x ∈ A) (hy : y ∈ B) : x * y * x⁻¹ ∈ B :=
  h.norm.conj_mem (⟨y,h.le hy⟩ : A) hy (⟨x,hx⟩ : A)

lemma NF.mk' (l : B ≤ A) (n : ∀ x ∈ A, ∀ y ∈ B, x * y * x⁻¹ ∈ B)
    (f : B.relIndex A ≠ 0) : NF A B :=
  ⟨l, ⟨fun y hy x => n x x.2 y hy⟩, f⟩

lemma NF.restrict (h : NF A B) (k : D ≤ A) : NF D (D ⊓ B) :=
  NF.mk' inf_le_left (fun _ hx _ hy =>
    ⟨D.mul_mem (D.mul_mem hx hy.1) (D.inv_mem hx), h.conj (k hx) hy.2⟩)
      (by rw [inf_relIndex_left]; exact mt (relIndex_eq_zero_of_le_right k) h.fin)

lemma core_exists (A B : Subgroup G) (h : B.relIndex A ≠ 0) :
    ∃ K, NF A K ∧ K ≤ B := by
  have : (B.subgroupOf A).FiniteIndex := finiteIndex_iff.mpr h
  let K := (B.subgroupOf A).normalCore
  refine ⟨liftS A K, ⟨lift_le K, by rw [lift_sub]; infer_instance,
    by rw [lift_idx]; exact finiteIndex_iff.mp inferInstance⟩, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (B.subgroupOf A).normalCore_le hx

-- Count simple factors of order at least 60 along a finite subnormal series.
-- Two distinct simple quotients give a diamond with the charges exchanged.
def charge (m : ℕ) : ℕ := if 60 ≤ m then 1 else 0

inductive Jump : Subgroup G → Subgroup G → ℕ → Prop where
  | make {A : Subgroup G} {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
      (p : A →* S) (hp : Function.Surjective p) :
      Jump A (liftS A p.ker) (charge (Nat.card S))

variable {i j : ℕ}

lemma lift_ker_idx {S : Type} [Group S] (p : A →* S) (hp : Function.Surjective p) :
    (liftS A p.ker).relIndex A = Nat.card S := by
  rw [lift_idx, index_ker, MonoidHom.range_eq_top.mpr hp, Nat.card_congr (Subgroup.topEquiv).toEquiv]

lemma Jump.info (h : Jump A B i) :
    NF A B ∧ B < A ∧ i = charge (B.relIndex A) := by
  cases h with
  | @make S _ _ _ p hp =>
    have hbig := Finite.one_lt_card (α := S)
    rw [lift_ker_idx p hp]
    refine ⟨⟨lift_le _, by rw [lift_sub]; infer_instance, ?_⟩, ⟨lift_le _,?_⟩,rfl⟩
    · rw [lift_ker_idx p hp]; omega
    · intro ht
      have t := relIndex_eq_one.mpr ht
      rw [lift_ker_idx p hp] at t
      omega

lemma Jump.slice (h : Jump A B i) (k : NF A D) (l : ¬D ≤ B) :
    Jump D (D ⊓ B) i ∧ B ⊔ D = A := by
  cases h with
  | @make S _ _ _ p hp =>
    have hsur : (D.subgroupOf A).map p = ⊤ := by
      rcases (k.norm.map p hp).eq_bot_or_eq_top with z|z
      · exfalso
        apply l
        intro x hx
        apply (mem_lift (k.le hx)).mpr
        have ht : p ⟨x,k.le hx⟩ ∈ (D.subgroupOf A).map p := ⟨_,hx,rfl⟩
        rwa [z, mem_bot] at ht
      · exact z
    let q := p.comp (Subgroup.inclusion k.le)
    have hq : Function.Surjective q := by
      intro y
      obtain ⟨x,hx,he⟩ := show y ∈ (D.subgroupOf A).map p by rw [hsur]; trivial
      exact ⟨⟨x,hx⟩, he⟩
    constructor
    · have hk : liftS D q.ker = D ⊓ liftS A p.ker := by
        ext x
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact ⟨x.2, ⟨Subgroup.inclusion k.le x,hx,rfl⟩⟩
        · rintro ⟨hx,hb⟩
          exact (mem_lift hx).mpr ((mem_lift (k.le hx)).mp hb)
      rw [← hk]
      exact .make q hq
    · refine le_antisymm (sup_le (lift_le _) k.le) ?_
      intro x hx
      obtain ⟨y,hy⟩ := hq (p ⟨x,hx⟩)
      have hk : (⟨x,hx⟩ : A) * (inclusion k.le y)⁻¹ ∈ p.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, ← hy]
        exact mul_inv_cancel _
      have hd : x * (y.val)⁻¹ ∈ liftS A p.ker := ⟨_,hk,rfl⟩
      simpa using (liftS A p.ker ⊔ D).mul_mem
        (show x * (y.val)⁻¹ ∈ liftS A p.ker ⊔ D from (show liftS A p.ker ≤ liftS A p.ker ⊔ D from le_sup_left) hd)
        (show y.val ∈ liftS A p.ker ⊔ D from (show D ≤ liftS A p.ker ⊔ D from le_sup_right) y.2)

lemma Jump.diamond (h : Jump A B i) (k : Jump A D j) :
    (B = D ∧ i = j) ∨ (Jump B (B ⊓ D) j ∧ Jump D (B ⊓ D) i) := by
  by_cases he : B = D
  · subst D
    exact .inl ⟨rfl,h.info.2.2.trans k.info.2.2.symm⟩
  have aux : ∀ {B D : Subgroup G} {i j : ℕ}, Jump A B i → Jump A D j →
      B ≠ D → ¬ B ≤ D := by
    intro B D i j hb hd hne hle
    have ht := (hb.slice hd.info.1 (fun t => hne (le_antisymm hle t))).2
    rw [sup_eq_right.mpr hle] at ht
    exact hd.info.2.1.ne ht
  exact .inr ⟨(k.slice h.info.1 (aux h k he)).1,
    inf_comm D B ▸ (h.slice k.info.1 (aux k h (Ne.symm he))).1⟩

inductive Tower : Subgroup G → Subgroup G → ℕ → Prop where
  | same (A : Subgroup G) : Tower A A 0
  | down {A B D : Subgroup G} {i j : ℕ} (h : Jump A B i) (t : Tower B D j) : Tower A D (i + j)

lemma Jump.tower (h : Jump A B i) : Tower A B i := by
  simpa using Tower.down h (.same _)

lemma Tower.info (h : Tower A B i) : B ≤ A ∧ B.relIndex A ≠ 0 := by
  induction h with
  | same => simp
  | down h _ ih => exact ⟨ih.1.trans h.info.1.le, relIndex_ne_zero_trans ih.2 h.info.1.fin⟩

lemma Tower.loop (h : Tower A A i) : i = 0 := by
  cases h with
  | same => rfl
  | down h t => exact (h.info.2.1.not_ge t.info.1).elim

lemma Tower.trans (h : Tower A B i) (k : Tower B D j) : Tower A D (i+j) := by
  induction h with
  | same => simpa
  | down h _ ih => rw [add_assoc]; exact .down h (ih k)

lemma Jump.cross (h : Jump A B i) (k : Tower A D j) :
    ∃ m n, Tower B (B ⊓ D) m ∧ Tower D (B ⊓ D) n ∧ i + m = j + n := by
  induction k generalizing B i with
  | same A =>
    rw [inf_eq_left.mpr h.info.1.le]
    exact ⟨0,_,.same _,h.tower,by omega⟩
  | @down A F D u v f t ih =>
    rcases h.diamond f with ⟨rfl,rfl⟩|⟨a,b⟩
    · rw [inf_eq_right.mpr t.info.1]
      exact ⟨_,0,t,.same _,by omega⟩
    · obtain ⟨m,n,hm,hn,hv⟩ := ih b
      rw [inf_assoc, inf_eq_right.mpr t.info.1] at hm hn
      exact ⟨_,_,.down a hm,hn,by omega⟩

lemma Tower.cross (h : Tower A B i) (k : Tower A D j) :
    ∃ m n, Tower B (B ⊓ D) m ∧ Tower D (B ⊓ D) n ∧ i + m = j + n := by
  induction h generalizing D j with
  | same =>
    rw [inf_eq_right.mpr k.info.1]
    exact ⟨_,0,k,.same _,by omega⟩
  | @down A F B u v f t ih =>
    obtain ⟨m,n,hm,hn,hv⟩ := f.cross k
    obtain ⟨p,q,hp,hq,hw⟩ := ih hm
    rw [← inf_assoc, inf_eq_left.mpr t.info.1] at hp hq
    exact ⟨_,_,hp,hn.trans hq,by omega⟩

lemma Tower.unique (h : Tower A B i) (k : Tower A B j) : i = j := by
  obtain ⟨m,n,hm,hn,hv⟩ := h.cross k
  rw [inf_idem] at hm hn
  rw [hm.loop,hn.loop,add_zero,add_zero] at hv
  exact hv

lemma Jump.maps {G' : Type} [Group G'] (f : G →* G') (hf : Function.Injective f)
    (h : Jump A B i) : Jump (A.map f) (B.map f) i := by
  cases h with
  | @make S _ _ _ p hp =>
    let e := A.equivMapOfInjective f hf
    let q := p.comp e.symm.toMonoidHom
    have hk : liftS (A.map f) q.ker = (liftS A p.ker).map f := by
      ext y
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨_,⟨_,show e.symm y ∈ p.ker from hy,rfl⟩,congrArg Subtype.val (e.apply_symm_apply y)⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
        refine ⟨e x,?_,rfl⟩
        change p (e.symm (e x)) = 1
        rwa [e.symm_apply_apply]
    rw [← hk]
    exact .make q (hp.comp e.symm.surjective)

lemma Tower.maps {G' : Type} [Group G'] (f : G →* G') (hf : Function.Injective f)
    (h : Tower A B i) : Tower (A.map f) (B.map f) i := by
  induction h with
  | same => exact .same _
  | down h _ ih => exact .down (h.maps f hf) ih


lemma NF.dichotomy (h : NF A B) (hle : B < A) :
    (∃ i, Jump A B i) ∨ ∃ K, NF A K ∧ B < K ∧ K < A := by
  classical
  let L := B.subgroupOf A
  have hn : L.Normal := h.norm
  have hf : L.FiniteIndex := finiteIndex_iff.mpr h.fin
  have ht : Nontrivial (A ⧸ L) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    have h0 := h.fin
    have h1 := mt relIndex_eq_one.mp hle.not_ge
    change 1 < B.relIndex A
    omega
  let p := QuotientGroup.mk' L
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective L
  have hker : liftS A p.ker = B := by
    unfold liftS p
    rw [QuotientGroup.ker_mk']
    exact map_subgroupOf_eq_of_le h.le
  by_cases hs : IsSimpleGroup (A ⧸ L)
  · exact .inl ⟨_,hker ▸ Jump.make p hp⟩
  right
  rw [_root_.isSimpleGroup_iff] at hs
  push Not at hs
  obtain ⟨K,hnK,hb,hk⟩ := hs ht
  let D := liftS A (K.comap p)
  have hnD : (D.subgroupOf A).Normal := by
    rw [show D = _ from rfl, lift_sub]
    exact hnK.comap p
  have hBD : B ≤ D := by
    rw [← hker]
    apply map_mono
    intro x hx
    change p x ∈ K
    rw [show p x = 1 from hx]
    exact K.one_mem
  refine ⟨D,⟨lift_le _, hnD,mt (relIndex_eq_zero_of_le_left hBD) h.fin⟩,
    lt_of_le_of_ne hBD ?_, lt_of_le_of_ne (lift_le _) ?_⟩
  · intro he
    have et := congrArg (fun Z : Subgroup G => Z.subgroupOf A) he
    change B.subgroupOf A = (liftS A (K.comap p)).subgroupOf A at et
    rw [lift_sub] at et
    apply hb
    apply comap_injective hp
    rw [MonoidHom.comap_bot, et.symm, QuotientGroup.ker_mk']
  · intro he
    have et := congrArg (fun Z : Subgroup G => Z.subgroupOf A) he
    change (liftS A (K.comap p)).subgroupOf A = A.subgroupOf A at et
    rw [lift_sub,subgroupOf_self] at et
    exact hk (comap_injective hp (by rw [comap_top]; exact et))

lemma NF.tower (h : NF A B) : ∃ i, Tower A B i := by
  suffices ∀ n, ∀ A B : Subgroup G, NF A B → B.relIndex A = n → ∃ i, Tower A B i from
    this _ A B h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro A B h rfl
    rcases h.le.eq_or_lt with he|hl
    · subst B
      exact ⟨_,.same _⟩
    rcases h.dichotomy hl with ⟨_,j⟩|⟨D,k,hd,ha⟩
    · exact ⟨_,j.tower⟩
    have w := relIndex_mul_relIndex B D A hd.le ha.le
    have hd0 := mt (relIndex_eq_zero_of_le_right ha.le) h.fin
    have h1 := mt relIndex_eq_one.mp ha.not_ge
    have h2 := mt relIndex_eq_one.mp hd.not_ge
    have h0 := k.fin
    have hlt : D.relIndex A < B.relIndex A := by
      rw [← w]
      exact lt_mul_of_one_lt_left (by omega) (by omega)
    have hlt' : B.relIndex D < B.relIndex A := by
      rw [← w]
      exact lt_mul_of_one_lt_right (by omega) (by omega)
    obtain ⟨_,t⟩ := ih _ hlt A D k rfl
    have h' : NF D B := by simpa [inf_eq_right.mpr hd.le] using h.restrict ha.le
    obtain ⟨_,s⟩ := ih _ hlt' D B h' rfl
    exact ⟨_,t.trans s⟩

lemma Tower.small (h : Tower A B i) (k : B.relIndex A < 60) : i = 0 := by
  induction h with
  | same => rfl
  | @down A D B m n q t ih =>
    have hf := (q.tower.trans t).info.2
    have hm := lt_of_le_of_lt (relIndex_le_of_le_left t.info.1 hf) k
    have hn := lt_of_le_of_lt (relIndex_le_of_le_right q.info.1.le hf) k
    rw [ih hn, q.info.2.2, charge, if_neg (not_le.mpr hm), add_zero]

lemma NF.small (h : NF A B) (k : B.relIndex A < 60) : Tower A B 0 := by
  obtain ⟨i,t⟩ := h.tower
  rwa [← t.small k]

-- Descend to a common subgroup and subtract the two counts. Crossing towers
-- at their intersection makes the difference additive and independent of choices.
def Balance (A B : Subgroup G) (d : ℤ) : Prop :=
  ∃ K i j, Tower A K i ∧ Tower B K j ∧ (i : ℤ) - j = d

variable {a b : ℤ}

lemma Balance.refl (A : Subgroup G) : Balance A A 0 := ⟨A,0,0,.same _,.same _,by simp⟩

lemma Balance.symm (h : Balance A B a) : Balance B A (-a) := by
  obtain ⟨K,i,j,p,q,rfl⟩ := h
  exact ⟨_,_,_,q,p,by omega⟩

lemma Balance.trans (h : Balance A B a) (k : Balance B D b) : Balance A D (a+b) := by
  obtain ⟨K,i,j,p,q,rfl⟩ := h
  obtain ⟨L,m,n,s,t,rfl⟩ := k
  obtain ⟨u,v,hu,hv,he⟩ := q.cross s
  exact ⟨_,_,_,p.trans hu,t.trans hv,by omega⟩

lemma Balance.uniq (h : Balance A B a) (k : Balance A B b) : a = b := by
  obtain ⟨K,i,j,p,q,e⟩ := h.trans k.symm
  have := p.unique q
  omega

lemma Balance.conj (h : Balance A B a) (g : G) : Balance (cj g A) (cj g B) a := by
  obtain ⟨K,i,j,p,q,e⟩ := h
  exact ⟨_,i,j,p.maps _ (MulAut.conj g).injective,q.maps _ (MulAut.conj g).injective,e⟩

lemma Tower.bal (h : Tower A B i) : Balance A B i := ⟨_,i,0,h,.same _,by simp⟩

lemma balance_exists (h : A.Commensurable B) : ∃ a, Balance A B a := by
  obtain ⟨K,hK,lK⟩ := core_exists A B h.2
  obtain ⟨L,hL,lL⟩ := core_exists B A h.1
  obtain ⟨_,p⟩ := hK.tower
  obtain ⟨_,q⟩ := hL.tower
  obtain ⟨_,s⟩ := (hL.restrict lK).tower
  obtain ⟨_,t⟩ := (hK.restrict lL).tower
  rw [inf_comm] at t
  exact ⟨_,(p.trans s).bal.trans (q.trans t).bal.symm⟩

lemma balance_mul {g k : G} (h : Balance A (cj g A) a) (l : Balance A (cj k A) b) :
    Balance A (cj (g*k) A) (a+b) := by
  rw [cj_mul]
  exact h.trans (l.conj g)

lemma balance_inv {g : G} (h : Balance A (cj g A) a) :
    Balance A (cj g⁻¹ A) (-a) := by
  have t := h.symm.conj g⁻¹
  rwa [← cj_mul, inv_mul_cancel, cj_one] at t

def flat (A : Subgroup G) : Subgroup G where
  carrier := {g | Balance A (cj g A) 0}
  one_mem' := by change Balance A (cj 1 A) 0; rw [cj_one]; exact Balance.refl _
  mul_mem' := by
    intro x y hx hy
    exact balance_mul (a := 0) (b := 0) hx hy
  inv_mem' := by
    intro x hx
    exact balance_inv (a := 0) hx

lemma balance_simple {C : Subgroup G} (hs : IsSimpleGroup C) (hc : Full A C)
    (ha : A ≠ ⊥) {g : G} (hg : g ∈ C) : Balance A (cj g A) 0 := by
  have hle : A ≤ C ⊓ flat A := by
    refine le_inf hc.le ?_
    intro x hx
    change Balance A (cj x A) 0
    rw [cj_eq hx]
    exact Balance.refl _
  have hn : ((C ⊓ flat A).subgroupOf C).Normal := by
    constructor
    intro y hy x
    obtain ⟨a,h⟩ := balance_exists ((hc x).mp x.2)
    have h' : Balance A (cj (y : G) A) 0 := hy.2
    have k := balance_mul (balance_mul h h') (balance_inv h)
    rw [add_zero, add_neg_cancel] at k
    exact ⟨(x*y*x⁻¹).2,k⟩
  rcases (Subgroup.isSimpleGroup_iff.mp hs).2 _ inf_le_left hn with z|z
  · exact (ha (eq_bot_iff.mpr (z ▸ hle : A ≤ ⊥))).elim
  exact (show g ∈ C ⊓ flat A from z.symm ▸ hg).2

lemma bal_comm (h : Balance A B a) : A.Commensurable B := by
  obtain ⟨_,_,_,p,q,_⟩ := h
  exact (comm_le p.info.1 p.info.2).symm.trans (comm_le q.info.1 q.info.2)

lemma obstruction {C : Subgroup G} (hs : IsSimpleGroup C) (hc : Full A C)
    (ha : A ≠ ⊥) {g : G} (h : Balance A B 0) (k : Balance A (cj g B) 1) : False := by
  have w := k.trans (h.conj g).symm
  have e := w.uniq (balance_simple hs hc ha ((hc g).mpr (bal_comm w)))
  omega


-- On the first cover we use aa and cc. On the second we split cc into bb
-- and dd. The second image contains A₅ and the point stabilizer has order 24.
abbrev Sheet := Fin 5
abbrev P5 := Equiv.Perm Sheet
def aa : P5 := Equiv.swap 0 1 * Equiv.swap 2 3
def bb : P5 := Equiv.swap 1 2
def dd : P5 := Equiv.swap 3 4
def cc : P5 := bb * dd
def rot : P5 := aa * cc

lemma rot_pow : rot ^ 5 = 1 := by
  ext x
  fin_cases x <;> rfl

lemma gen_top (H : Subgroup P5) (a : aa ∈ H) (b : bb ∈ H) (d : dd ∈ H) : H = ⊤ := by
  have prime : Nat.Prime (Fintype.card Sheet) := by decide
  have ho : orderOf rot = Fintype.card Sheet := by
    rw [Fintype.card_fin]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply orderOf_eq_prime rot_pow
    · intro h
      have hx := DFunLike.congr_fun h 0
      change (1 : Sheet) = 0 at hx
      contradiction
  have hs : rot.support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    fin_cases x <;> decide
  have hbb : bb.IsSwap := ⟨1,2,by decide,rfl⟩
  apply top_unique
  rw [← Equiv.Perm.closure_prime_cycle_swap prime
    (Equiv.Perm.isCycle_of_prime_order'' prime ho) hs hbb]
  rw [Subgroup.closure_le]
  rintro _ (rfl|h)
  · exact H.mul_mem a (H.mul_mem b d)
  · exact (Set.mem_singleton_iff.mp h).symm ▸ b

def twoForms (z : Fin 5 × Bool) : P5 :=
  (if z.2 then aa else (1 : P5)) * rot ^ (z.1.val)

lemma twoForms_one : (1 : P5) ∈ Set.range twoForms := ⟨(0,false),by simp [twoForms]⟩

lemma twoForms_a {p : P5} (h : p ∈ Set.range twoForms) : aa * p ∈ Set.range twoForms := by
  obtain ⟨⟨i,b⟩,rfl⟩ := h
  have ha : aa * aa = 1 := by ext x; fin_cases x <;> rfl
  refine ⟨(i,!b),?_⟩
  cases b <;> simp [twoForms, ← mul_assoc, ha]

lemma twoForms_c {p : P5} (h : p ∈ Set.range twoForms) : cc * p ∈ Set.range twoForms := by
  obtain ⟨⟨i,b⟩,rfl⟩ := h
  have ha : aa * aa = 1 := by ext x; fin_cases x <;> rfl
  have hc : cc * cc = 1 := by ext x; fin_cases x <;> rfl
  have he : cc = aa * rot := by rw [rot, ← mul_assoc, ha, one_mul]
  have hv : cc * aa * rot = 1 := by rw [rot,mul_assoc,← mul_assoc aa,ha,one_mul,hc]
  have aux (n : ℕ) (a : Bool) : (if a then aa else (1 : P5)) * rot ^ n ∈ Set.range twoForms := by
    refine ⟨(⟨n % 5, Nat.mod_lt _ (by decide)⟩,a),?_⟩
    unfold twoForms
    dsimp only
    congr 1
    conv => rhs; rw [← Nat.mod_add_div n 5, pow_add, pow_mul, rot_pow, one_pow, mul_one]
  cases b
  · simp only [twoForms, Bool.false_eq_true, if_false, one_mul]
    rw [he,mul_assoc,← pow_succ']
    exact aux _ true
  · simp only [twoForms, if_true]
    rw [← mul_assoc]
    have hr : cc * aa = rot ^ 4 := by
      calc
        _ = cc * aa * (rot * rot ^ 4) := by rw [← pow_succ',rot_pow,mul_one]
        _ = _ := by rw [← mul_assoc,hv,one_mul]
    rw [hr,← pow_add]
    simpa using aux (4 + i.val) false

def fixSheet (A : Subgroup G) (p : A →* P5) : Subgroup G :=
  liftS A ((MulAction.stabilizer P5 (0 : Sheet)).comap p)

lemma mem_fix {p : A →* P5} {x : G} (hx : x ∈ A) :
    x ∈ fixSheet A p ↔ p ⟨x,hx⟩ 0 = 0 := mem_lift hx

lemma lift_ker_nf {S : Type} [Group S] [Finite S] (p : A →* S) : NF A (liftS A p.ker) := by
  refine ⟨lift_le _,by rw [lift_sub]; infer_instance, ?_⟩
  rw [lift_idx, index_ker]
  exact Nat.card_pos.ne'

lemma fix_incl (p : A →* P5) : liftS A p.ker ≤ fixSheet A p := by
  rintro _ ⟨x,hx,rfl⟩
  apply (mem_fix x.2).mpr
  change p x 0 = 0
  rw [show p x = 1 from hx]
  rfl

lemma fix_bal_small (p : A →* P5) (hp : ∀ x, p x ∈ Set.range twoForms) :
    Balance A (fixSheet A p) 0 := by
  have h := lift_ker_nf p
  have hm : (liftS A p.ker).relIndex A < 60 := by
    rw [lift_idx, index_ker]
    have hl : (p.range : Set P5) ⊆ Set.range twoForms := by
      rintro _ ⟨x,rfl⟩
      exact hp x
    refine lt_of_le_of_lt (Nat.card_le_card_of_injective (Set.inclusion hl)
      (Set.inclusion_injective hl)) ?_
    refine lt_of_le_of_lt (Nat.card_le_card_of_surjective (Set.rangeFactorization twoForms) Set.rangeFactorization_surjective) ?_
    simp
  have h' := h.restrict (show fixSheet A p ≤ A from lift_le _)
  rw [inf_eq_right.mpr (fix_incl p)] at h'
  have ht := h'.small (lt_of_le_of_lt (relIndex_le_of_le_right (lift_le _) h.fin) hm)
  exact ⟨_,_,_,h.small hm,ht,by simp⟩

lemma fix_bal_big (p : A →* P5) (hp : Function.Surjective p) :
    Balance A (fixSheet A p) 1 := by
  let L := alternatingGroup Sheet
  let K := liftS A (L.comap p)
  have hl : K.relIndex A = 2 := by
    rw [lift_idx, index_comap_of_surjective _ hp]
    exact alternatingGroup.index_eq_two
  have hn : NF A K := ⟨lift_le _,by unfold K; rw [lift_sub]; infer_instance,by omega⟩
  have ha : IsSimpleGroup L := alternatingGroup.isSimpleGroup (by simp [Sheet])
  let q : K →* L :=
    (p.comp (inclusion hn.le)).codRestrict L (fun x => (mem_lift (hn.le x.2)).mp x.2)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x,hx⟩ := hp y.1
    have hx' : x.val ∈ K := (mem_lift x.2).mpr (show p x ∈ L by rw [hx]; exact y.2)
    exact ⟨⟨x.val,hx'⟩,Subtype.ext hx⟩
  have he : liftS K q.ker = liftS A p.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨inclusion hn.le y,congrArg Subtype.val (show q y = 1 from hy),rfl⟩
    · rintro ⟨y,hy,rfl⟩
      have hk : y.val ∈ K := (mem_lift y.2).mpr
        (show p y ∈ L by rw [show p y = 1 from hy]; exact L.one_mem)
      exact (mem_lift hk).mpr (show q ⟨y.val,hk⟩ = 1 from Subtype.ext hy)
  have ht := Jump.make q hq
  rw [he, show Nat.card L = 60 by unfold L; rw [nat_card_alternatingGroup]; simp [Sheet]; decide] at ht
  have hr := (lift_ker_nf p).restrict (show fixSheet A p ≤ A from lift_le _)
  rw [inf_eq_right.mpr (fix_incl p)] at hr
  have hf : (fixSheet A p).relIndex A = 5 := by
    rw [fixSheet, lift_idx, index_comap_of_surjective _ hp, MulAction.index_stabilizer_of_transitive]
    simp [Sheet]
  have hw := relIndex_mul_relIndex _ _ _ (fix_incl p) (show fixSheet A p ≤ A from lift_le _)
  rw [hf, lift_ker_idx p hp, Nat.card_perm] at hw
  have hh : Nat.card Sheet = 5 := by simp [Sheet]
  rw [hh, show Nat.factorial 5 = 120 by decide] at hw
  exact ⟨_,_,_,(hn.small (by omega)).trans ht.tower,hr.small (by omega),by decide⟩

end TreeObstruction
namespace TreeObstruction
open SimpleGraph
open SimpleGraph.Walk

variable {V : Type} {T : SimpleGraph V} {c : V → Bool} {n : ℕ}

structure Regular (T : SimpleGraph V) (c : V → Bool) (n : ℕ) : Prop where
  lower : 3 ≤ n
  tree : T.IsTree
  deg : ∀ x, Nonempty ({y : V // T.Adj x y} ≃ Fin n)
  bip : ∀ x y, T.Adj x y → c x ≠ c y

lemma move_adj (g : Preserving T c) {x y : V} :
    T.Adj (g • x) (g • y) ↔ T.Adj x y := g.2.1 x y

lemma move_col (g : Preserving T c) (x : V) : c (g • x) = c x := g.2.2 x

lemma perm_ext {g k : Preserving T c} (h : ∀ x : V, g • x = k • x) : g = k :=
  Subtype.ext (Equiv.ext h)

lemma walk_all (H : SimpleGraph V) {x : V} (P : V → Prop)
    (hx : P x) (step : ∀ v w, H.Adj v w → P v → P w)
    {y : V} (hy : H.Reachable x y) : P y := by
  obtain ⟨p⟩ := hy
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (step _ _ h hx)

lemma tree_all (t : T.IsTree) (x : V) (P : V → Prop)
    (hx : P x) (step : ∀ v w, T.Adj v w → P v → P w) : ∀ y, P y :=
  fun y => walk_all T P hx step (t.connected x y)

lemma tree_parent (t : T.IsTree) {r : V} (p : ∀ x, T.Walk x r)
    (hp : ∀ x, (p x).IsPath) {x y : V} (h : T.Adj x y)
    (hle : (p x).length ≤ (p y).length) : p y = .cons h.symm (p x) := by
  classical
  apply (t.existsUnique_path y r).unique (hp y)
  refine (cons_isPath_iff _ _).mpr ⟨hp _,fun hy => ?_⟩
  have he : (p x).takeUntil y hy = .cons h .nil :=
    (t.existsUnique_path _ _).unique ((hp x).takeUntil _) (by simp [h.ne])
  have hd : (p x).dropUntil y hy = p y :=
    (t.existsUnique_path _ _).unique ((hp x).dropUntil _) (hp y)
  rw [← take_spec _ hy] at hle
  simp [he,hd] at hle

lemma many (t : T.IsTree) (S : Set V) (hne : S.Nonempty)
    (step : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, T.Adj x y ∧ T.Adj x z ∧ y ≠ z) :
    S.Infinite := by
  classical
  intro h
  choose p hp _ using (fun x => t.existsUnique_path x hne.choose)
  obtain ⟨x,hx,hm⟩ := h.toFinset.exists_max_image (fun v => (p v).length) (by simpa using hne)
  simp only [Set.Finite.mem_toFinset] at hx hm
  obtain ⟨y,hy,z,hz,hxy,hxz,hne'⟩ := step x hx
  have l := hm y hy
  have l' := hm z hz
  have he := (tree_parent t p hp hxy.symm l).symm.trans (tree_parent t p hp hxz.symm l')
  apply hne'
  simpa using congrArg (fun w => w.snd) he

def feed (D : V → Type) (f : ∀ x y, T.Adj x y → D y → D x)
    {r : V} (a : D r) {x : V} (p : T.Walk x r) : D x :=
  match p with
  | .nil => a
  | .cons h q => f _ _ h (feed D f a q)

-- A reversible local relation can be propagated from the root along unique
-- paths. This applies to permutations and also to vertex-dependent states.
lemma grow (t : T.IsTree) (D : V → Type) (R : ∀ x y, D x → D y → Prop)
    (swap : ∀ x y, T.Adj x y → ∀ a b, R x y a b → R y x b a)
    (step : ∀ x y, T.Adj x y → ∀ a, ∃ b, R x y a b) (r : V) (a : D r) :
    ∃ s : ∀ x, D x, s r = a ∧ ∀ x y, T.Adj x y → R x y (s x) (s y) := by
  classical
  choose p hp hu using (fun x => t.existsUnique_path x r)
  choose f hf using (fun x y (h : T.Adj x y) b => step y x h.symm b)
  let s := fun x => feed D f a (p x)
  refine ⟨s,?_,?_⟩
  · have idp : p r = .nil := (t.existsUnique_path _ _).unique (hp r) Walk.IsPath.nil
    simp [s,idp,feed]
  · intro x y h
    wlog hle : (p x).length ≤ (p y).length generalizing x y
    · exact swap y x h.symm _ _ (this y x h.symm (le_of_not_ge hle))
    unfold s
    rw [tree_parent t p hp h hle]
    exact hf y x h.symm _

lemma local_perm (t : T.IsTree) (f : V → V)
    (adj : ∀ x y, T.Adj x y → T.Adj (f x) (f y))
    (inj : ∀ x y z, T.Adj x y → T.Adj x z → f y = f z → y = z)
    (onto : ∀ x z, T.Adj (f x) z → ∃ y, T.Adj x y ∧ f y = z) :
    Function.Bijective f ∧ ∀ x y, T.Adj (f x) (f y) ↔ T.Adj x y := by
  obtain ⟨r⟩ := t.connected.nonempty
  let D := fun x => {y // f y = x}
  let R := fun (x y : V) (a : D x) (b : D y) => T.Adj a.val b.val
  have step : ∀ x y, T.Adj x y → ∀ a, ∃ b, R x y a b := by
    intro x y h a
    obtain ⟨w,hw,he⟩ := onto a.val y (by rw [a.property]; exact h)
    exact ⟨⟨w,he⟩,hw⟩
  obtain ⟨s,hs,hr⟩ := grow t D R (fun _ _ _ _ _ h => h.symm) step (f r) ⟨r,rfl⟩
  have hv : ∀ x, (s (f x)).val = x := by
    apply tree_all t r
    · rw [hs]
    · intro x y h hx
      have ha := hr _ _ (adj x y h)
      unfold R at ha
      rw [hx] at ha
      exact inj x _ _ ha h (s _).property
  have hi : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse (fun y => (s y).val) f from hv)
  refine ⟨⟨hi,fun y => ⟨_, (s y).property⟩⟩,fun x y => ⟨fun h => ?_,adj x y⟩⟩
  obtain ⟨z,hz,e⟩ := onto _ _ h
  exact hi e ▸ hz


lemma integrate {M : Type} [Group M] (t : T.IsTree) (l : V → V → M)
    (sym : ∀ x y, T.Adj x y → l y x * l x y = 1) (r : V) :
    ∃ p : V → M, p r = 1 ∧ ∀ x y, T.Adj x y → p y = l x y * p x := by
  refine grow t (fun _ => M) (fun x y a b => b = l x y * a) ?_
    (fun _ _ _ a => ⟨_,rfl⟩) r 1
  intro x y h a b e
  rw [e, ← mul_assoc,sym x y h,one_mul]

lemma parallel {M : Type} [Group M] {A : Subgroup (Preserving T c)} (t : T.IsTree)
    (p : V → M) (f : A →* M)
    (eqv : ∀ g : A, ∀ x y, T.Adj x y →
      p (g.val • y) * (p (g.val • x))⁻¹ * f g = f g * (p y * (p x)⁻¹)) :
    ∃ ρ : A →* M, ∀ g : A, ∀ x, ρ g = (p (g.val • x))⁻¹ * f g * p x := by
  obtain ⟨r⟩ := t.connected.nonempty
  let a := fun g : A => (p (g.val • r))⁻¹ * f g * p r
  have ha (g : A) : ∀ x, a g = (p (g.val • x))⁻¹ * f g * p x := by
    apply tree_all t r
    · rfl
    intro x y h hx
    rw [hx]
    have hh := congrArg (fun z => (p (g.val • y))⁻¹ * z * p x) (eqv g x y h)
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hh
  refine ⟨⟨⟨a,?_⟩,?_⟩,ha⟩
  · simp [a]
  · intro g k
    change a (g*k) = a g * a k
    rw [ha (g*k) r,ha g (k.val • r),ha k r]
    simp [mul_smul,mul_assoc]

lemma voltage {M : Type} [Group M] {A : Subgroup (Preserving T c)} (t : T.IsTree)
    (p : V → M) (l : V → V → M)
    (hp : ∀ x y, T.Adj x y → p y = l x y * p x)
    (hl : ∀ g ∈ A, ∀ x y, T.Adj x y → l (g • x) (g • y) = l x y) :
    ∃ ρ : A →* M, ∀ g : A, ∀ x, ρ g = (p (g.val • x))⁻¹ * p x := by
  have he (g : A) (x y : V) (h : T.Adj x y) :
      p (g.val • y) * (p (g.val • x))⁻¹ * (1 : A →* M) g =
        (1 : A →* M) g * (p y * (p x)⁻¹) := by
    rw [hp _ _ ((move_adj g.val).mpr h),hp _ _ h,hl g.val g.2 x y h]
    simp
  obtain ⟨ρ,hρ⟩ := parallel t p 1 he
  exact ⟨ρ,fun g x => by simpa using hρ g x⟩

lemma Regular.three (h : Regular T c n) (x : V) :
    ∃ a b d : V, T.Adj x a ∧ T.Adj x b ∧ T.Adj x d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  obtain ⟨e⟩ := h.deg x
  have hl := h.lower
  refine ⟨(e.symm ⟨0,by omega⟩).val,(e.symm ⟨1,by omega⟩).val,
    (e.symm ⟨2,by omega⟩).val, Subtype.property _,Subtype.property _,Subtype.property _,?_,?_,?_⟩
  all_goals
    intro he
    have := congrArg Fin.val (e.symm.injective (Subtype.ext he))
    nomatch this

lemma Regular.neighbors (h : Regular T c n) (x : V) :
    (T.neighborSet x).Finite := by
  obtain ⟨e⟩ := h.deg x
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)

lemma Regular.infinite (h : Regular T c n) : Infinite V := by
  apply Set.infinite_univ_iff.mp
  have := h.tree.connected.nonempty
  apply many h.tree Set.univ Set.univ_nonempty
  intro x _
  obtain ⟨a,b,d,ha,hb,_,hab,_⟩ := h.three x
  exact ⟨a,trivial,b,trivial,ha,hb,hab⟩

variable {Γ N : Subgroup (Preserving T c)}

noncomputable def sizeAt (Γ : Subgroup (Preserving T c)) (x : V) :=
  Nat.card (MulAction.stabilizer Γ x)

-- Finite covolume implies that for each bound only finitely many orbits
-- have stabilizer order below the bound. This weaker property suffices.
structure LData (Γ : Subgroup (Preserving T c)) : Prop where
  fin : ∀ x : V, Finite (MulAction.stabilizer Γ x)
  reps : ∀ m : ℕ, ∃ s : Set V, s.Finite ∧
    ∀ x, sizeAt Γ x ≤ m → ∃ g ∈ Γ, g • x ∈ s

lemma size_move (x : V) (g : Preserving T c) (hg : g ∈ Γ) :
    sizeAt Γ (g • x) = sizeAt Γ x :=
  (Nat.card_congr (MulAction.stabilizerEquivStabilizer
    (g := (⟨g,hg⟩ : Γ)) (a := x) rfl).toEquiv).symm

lemma LData.pos (h : LData Γ) (x : V) : 0 < sizeAt Γ x := by
  have := h.fin x
  exact Nat.card_pos

lemma lattice_data (l : TreeLattice (Preserving T c) Γ) : LData Γ := by
  obtain ⟨hf,D,hd,hs⟩ := l
  have hf' : ∀ x : V, Finite (MulAction.stabilizer Γ x) := hf
  change Summable (fun y : D => (sizeAt Γ y.val : ℝ)⁻¹) at hs
  refine ⟨hf',fun m => ?_⟩
  let ε := (((m : ℝ) + 1)⁻¹)
  have hp : 0 < ε := by unfold ε; positivity
  have ht := Filter.eventually_cofinite.mp
    (hs.tendsto_cofinite_zero.eventually_lt_const hp)
  refine ⟨_,ht.image Subtype.val,?_⟩
  intro x hx
  obtain ⟨y,⟨g,he⟩,_⟩ := hd x
  change g.val • x = y.val at he
  refine ⟨g.val,g.2,y,?_,he.symm⟩
  change ¬(sizeAt Γ y.val : ℝ)⁻¹ < ε
  rw [← he, size_move x g.val g.2]
  have hi := hf' x
  have hn : 0 < sizeAt Γ x := Nat.card_pos
  apply not_lt.mpr
  apply inv_anti₀ (by positivity : 0 < (sizeAt Γ x : ℝ))
  linarith [show (sizeAt Γ x : ℝ) ≤ m by exact_mod_cast hx]

def FreeOn (N : Subgroup (Preserving T c)) (s : Set V) : Prop :=
  ∀ g ∈ N, ∀ x ∈ s, g • x ∈ s → g = 1

lemma LData.sparse (l : LData Γ) (h : N.relIndex Γ ≠ 0)
    (s : Set V) (hs : FreeOn N s) : s.Finite := by
  classical
  have : Finite (Γ ⧸ N.subgroupOf Γ) :=
    finiteIndex_iff_finite_quotient.mp (finiteIndex_iff.mpr h)
  let q : Γ → Γ ⧸ N.subgroupOf Γ := QuotientGroup.mk
  obtain ⟨d,hd,hr⟩ := l.reps (N.relIndex Γ)
  have bound (x : V) (hx : x ∈ s) : sizeAt Γ x ≤ N.relIndex Γ := by
    apply Nat.card_le_card_of_injective (fun g : MulAction.stabilizer Γ x => q g.val)
    intro a b he
    have hm : a.val.val⁻¹ * b.val.val ∈ N :=
      (QuotientGroup.eq (a := a.val) (b := b.val) (s := N.subgroupOf Γ)).mp he
    have ha : a.val.val • x = x := a.2
    have hb : b.val.val • x = x := b.2
    have h1 := hs _ hm x hx (by rw [mul_smul,hb,inv_smul_eq_iff.mpr ha.symm]; exact hx)
    exact Subtype.ext (Subtype.ext (inv_mul_eq_one.mp h1))
  choose f hf hr' using (fun x : s => hr x.val (bound _ x.2))
  have := hd.to_subtype
  let a : s → d × (Γ ⧸ N.subgroupOf Γ) :=
    fun x => (⟨_,hr' x⟩,q ⟨f x,hf x⟩)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective a
  intro x y he
  have eq : f x • x.val = f y • y.val := congrArg (fun t => t.1.val) he
  have he' : (f x)⁻¹ * f y ∈ N :=
    (QuotientGroup.eq (a := (⟨_,hf x⟩ : Γ)) (b := ⟨_,hf y⟩)
      (s := N.subgroupOf Γ)).mp (congrArg Prod.snd he)
  have hw : ((f x)⁻¹ * f y) • y.val = x.val := by rw [mul_smul,← eq,inv_smul_smul]
  have h1 := hs _ he' y.val y.2 (hw.symm ▸ x.2)
  rw [h1,one_smul] at hw
  exact Subtype.ext hw.symm

lemma LData.ne_bot (l : LData Γ) (h : Regular T c n) : Γ ≠ ⊥ := by
  intro he
  have := h.infinite
  exact (Set.infinite_univ_iff.mpr this) (l.sparse
    (N := Γ) (by simp) _ (fun g hg _ _ _ => mem_bot.mp (he ▸ hg)))

lemma LData.movers (l : LData Γ) (x y : V) :
    {g : Preserving T c | g ∈ Γ ∧ g • x = y}.Finite := by
  by_cases h : ∃ g ∈ Γ, g • x = y
  · obtain ⟨k,hk,rfl⟩ := h
    have := l.fin x
    apply (Set.finite_range (fun a : MulAction.stabilizer Γ x => k * a.val.val)).subset
    rintro g ⟨hg,e⟩
    refine ⟨⟨⟨k⁻¹ * g,Γ.mul_mem (Γ.inv_mem hk) hg⟩,?_⟩,?_⟩
    · change (k⁻¹ * g) • x = x
      rw [mul_smul,e,inv_smul_smul]
    · exact mul_inv_cancel_left k g
  · simp only [not_exists,not_and] at h
    exact Set.finite_empty.subset (fun g hg => (h g hg.1 hg.2).elim)

lemma LData.movers_set (l : LData Γ) (s : Set V) (hs : s.Finite) :
    {g : Preserving T c | g ∈ Γ ∧ ∃ x ∈ s, g • x ∈ s}.Finite := by
  apply (hs.biUnion (fun x _ => hs.biUnion (fun y _ => l.movers x y))).subset
  rintro g ⟨hg,x,hx,hgx⟩
  exact Set.mem_biUnion hx (Set.mem_biUnion hgx ⟨hg,rfl⟩)

lemma Regular.large (h : Regular T c n) (l : LData Γ) (u : V) :
    ∃ s : Set V, s.Finite ∧ ∃ U : Set V, u ∈ U ∧
      (∀ x ∈ U, ∃ g ∈ Γ, g • x ∈ s) ∧
      ∀ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, T.Adj x y ∧ T.Adj x z ∧ y ≠ z := by
  classical
  let P := fun x => sizeAt Γ x ≤ sizeAt Γ u
  let U := {x | P x ∨ ∃ y, T.Adj x y ∧ P y}
  obtain ⟨d,hd,hr⟩ := l.reps (sizeAt Γ u)
  refine ⟨_,hd.union (hd.biUnion (fun v _ => h.neighbors v)),U,Or.inl le_rfl,?_,?_⟩
  · rintro x (hx | ⟨y,hxy,hy⟩)
    · obtain ⟨g,hg,e⟩ := hr x hx
      exact ⟨g,hg,.inl e⟩
    · obtain ⟨g,hg,e⟩ := hr y hy
      exact ⟨g,hg,.inr (Set.mem_biUnion e ((move_adj g).mpr hxy.symm))⟩
  intro x hx
  by_cases ht : P x
  · obtain ⟨a,b,_,ha,hb,_,hab,_⟩ := h.three x
    exact ⟨a,.inr ⟨x,ha.symm,ht⟩,b,.inr ⟨x,hb.symm,ht⟩,ha,hb,hab⟩
  obtain ⟨y,hxy,hy⟩ := hx.resolve_left ht
  have hex : ∃ g ∈ Γ, g • x = x ∧ g • y ≠ y := by
    by_contra! hh
    have hle : MulAction.stabilizer Γ x ≤ MulAction.stabilizer Γ y :=
      fun g hg => hh g.val g.2 hg
    have := l.fin y
    have hsize : sizeAt Γ x ≤ sizeAt Γ y :=
      Nat.card_le_card_of_injective (inclusion hle) (inclusion_injective hle)
    exact ht (hsize.trans hy)
  obtain ⟨g,hg,hgx,hgy⟩ := hex
  have ha := (move_adj g).mpr hxy
  rw [hgx] at ha
  exact ⟨y,Or.inl hy,_,Or.inl ((size_move y g hg).symm ▸ hy : sizeAt Γ (g • y) ≤ _),
    hxy,ha,Ne.symm hgy⟩

lemma many_component (h : T.IsTree) (U : Set V)
    (step : ∀ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, T.Adj x y ∧ T.Adj x z ∧ y ≠ z)
    (P : V → Prop) (u : V) (hu : u ∈ U) (hpu : P u)
    (hp : ∀ x ∈ U, ∀ y ∈ U, T.Adj x y → P x → P y) :
    {x | x ∈ U ∧ P x}.Infinite := by
  refine many h {x | x ∈ U ∧ P x} ⟨u,hu,hpu⟩ ?_
  rintro x ⟨hx,hpx⟩
  obtain ⟨y,hy,z,hz,ha,hb,e⟩ := step x hx
  exact ⟨y,⟨hy,hp x hx y hy ha hpx⟩,z,⟨hz,hp x hx z hz hb hpx⟩,ha,hb,e⟩

-- A free action is a disjoint union of regular actions.
section Frames

variable {H X Y I : Type} [Group H]

lemma choose_orbit (H : Type) [Group H] (X : Type) [MulAction H X] :
    ∃ (r : X → X) (a : X → H),
      (∀ x, a x • r x = x) ∧ ∀ g : H, ∀ x, r (g • x) = r x := by
  classical
  let q := Quotient.mk (MulAction.orbitRel H X)
  let r := fun x => (q x).out
  have hr (x : X) : ∃ g : H, g • r x = x := by
    apply MulAction.mem_orbit_iff.mp
    apply MulAction.orbitRel_apply.mp
    exact Quotient.exact (Quotient.out_eq (q x)).symm
  choose a ha using hr
  refine ⟨r,a,ha,fun g x => congrArg Quotient.out ?_⟩
  exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)

lemma free_decomp (f : H →* Equiv.Perm X)
    (hf : ∀ g x, f g x = x → g = 1) :
    ∃ (Q : Type) (e : X ≃ H × Q), ∀ g x, e (f g x) = (g * (e x).1,(e x).2) := by
  classical
  let := MulAction.compHom X f
  let Q := MulAction.orbitRel.Quotient H X
  let m : H × Q → X := fun z => f z.1 z.2.out
  have hm (z : H × Q) : Quotient.mk (MulAction.orbitRel H X) (m z) = z.2 := by
    apply Eq.trans _ (Quotient.out_eq z.2)
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨z.1,rfl⟩)
  have bij : Function.Bijective m := by
    constructor
    · rintro ⟨a,q⟩ ⟨b,r⟩ h
      have he : q = r := (hm (a,q)).symm.trans ((congrArg _ h).trans (hm (b,r)))
      subst r
      change f a q.out = f b q.out at h
      have hh := hf (b⁻¹*a) q.out (by rw [map_mul,map_inv,Equiv.Perm.mul_apply,h];simp)
      rw [inv_mul_eq_one.mp hh]
    · intro x
      let q : Q := Quotient.mk _ x
      have ho : MulAction.orbitRel H X x q.out := Quotient.exact (Quotient.out_eq q).symm
      obtain ⟨a,ha⟩ := MulAction.orbitRel_apply.mp ho
      exact ⟨(a,q),ha⟩
  let e := Equiv.ofBijective m bij
  refine ⟨Q,e.symm,fun g x => ?_⟩
  obtain ⟨⟨a,q⟩,rfl⟩ := e.surjective x
  rw [e.symm_apply_apply,Equiv.symm_apply_eq]
  change f g (f a q.out) = f (g*a) q.out
  rw [map_mul];rfl

lemma free_compare [Finite H] [Finite X] (f g : H →* Equiv.Perm X)
    (hf : ∀ h x, f h x = x → h = 1) (hg : ∀ h x, g h x = x → h = 1) :
    ∃ e : Equiv.Perm X, ∀ h, e * f h = g h * e := by
  obtain ⟨Q,u,hu⟩ := free_decomp f hf
  obtain ⟨R,v,hv⟩ := free_decomp g hg
  have hQ : Finite Q := Finite.of_injective (fun x => u.symm (1,x))
    (fun _ _ he => congrArg Prod.snd (u.symm.injective he))
  have hR : Finite R := Finite.of_injective (fun x => v.symm (1,x))
    (fun _ _ he => congrArg Prod.snd (v.symm.injective he))
  have he := Nat.card_congr (u.symm.trans v)
  rw [Nat.card_prod, Nat.card_prod] at he
  obtain ⟨k⟩ := Finite.card_eq.mp (Nat.eq_of_mul_eq_mul_left Nat.card_pos he)
  let a := (Equiv.refl H).prodCongr k
  refine ⟨u.trans (a.trans v.symm),fun h => ?_⟩
  ext x
  apply v.injective
  simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, v.apply_symm_apply, hu, hv]
  rfl

def diag (I X : Type) : Equiv.Perm X →* Equiv.Perm (I × X) where
  toFun e := (Equiv.refl I).prodCongr e
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

def leftPerm (H X : Type) [Group H] : H →* Equiv.Perm (H × X) where
  toFun g := (Equiv.mulLeft g).prodCongr (Equiv.refl X)
  map_one' := by ext x <;> simp [Equiv.mulLeft]
  map_mul' _ _ := by ext x <;> simp [Equiv.mulLeft,mul_assoc]

lemma leftPerm_free (g : H) (z : H × X) (e : leftPerm H X g z = z) : g = 1 := by
  have h : g * z.1 = z.1 := congrArg Prod.fst e
  exact mul_right_cancel (h.trans (one_mul z.1).symm)

def switchFirst (H Q R : Type) : Equiv.Perm ((H × Q) × H × R) where
  toFun z := ((z.2.1,z.1.2),z.1.1,z.2.2)
  invFun z := ((z.2.1,z.1.2),z.1.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

-- Exchange the two regular K coordinates to make the K action take place
-- entirely on the finite second factor.
lemma small_frame [Finite X] (K : Subgroup H) [Finite K] (hd : Nat.card K ∣ Nat.card X) :
    ∃ e : Equiv.Perm (H × X), ∀ k ∈ K, e * leftPerm H X k * e⁻¹ ∈ (diag H X).range := by
  obtain ⟨d,hd⟩ := hd
  obtain ⟨u⟩ : Nonempty (X ≃ K × Fin d) :=
    Finite.card_eq.mp (by rw [Nat.card_prod,Nat.card_fin,hd])
  let f : K →* Equiv.Perm H := (MulAction.toPermHom H H).comp K.subtype
  have hf (g : K) (x : H) (he : f g x = x) : g = 1 := by
    change g.val * x = x at he
    exact Subtype.ext (mul_right_cancel (he.trans (one_mul x).symm))
  obtain ⟨Q,v,hv⟩ := free_decomp f hf
  let a := v.prodCongr u
  let w := switchFirst K Q (Fin d)
  let e := a.trans (w.trans a.symm)
  refine ⟨e,fun k hk => ?_⟩
  let g : K := ⟨k,hk⟩
  let m := u.trans ((leftPerm K (Fin d) g).trans u.symm)
  refine ⟨m,?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext x
  all_goals
    have he : v (k * x.1) = (g * (v x.1).1,(v x.1).2) := hv g x.1
    simp [m,e,w,switchFirst,diag,leftPerm,Equiv.mulLeft,a,he,g]
end Frames

section LocalFrames

variable {J H X : Type} [Group J] [Group H]

lemma diag_inj (H X : Type) [Nonempty H] : Function.Injective (diag H X) := by
  intro f g h
  ext x
  exact congrArg (fun p : Equiv.Perm (H × X) => (p (Classical.arbitrary H,x)).2) h

lemma diag_decomp (f : J →* Equiv.Perm (H × X))
    (h : ∀ g, f g ∈ (diag H X).range) (hf : ∀ g x, f g x = x → g = 1) :
    ∃ p : J →* Equiv.Perm X, (∀ g, diag H X (p g) = f g) ∧
      ∀ g x, p g x = x → g = 1 := by
  choose p hp using (fun g => MonoidHom.mem_range.mp (h g))
  have h1 : p 1 = 1 := diag_inj H X (by rw [hp,map_one,map_one])
  have h2 : ∀ g k, p (g*k) = p g * p k :=
    fun g k => diag_inj H X (by rw [map_mul,hp,hp,hp,map_mul])
  refine ⟨⟨⟨p,h1⟩,h2⟩,hp,?_⟩
  intro g x he
  change p g x = x at he
  apply hf g (1,x)
  rw [← hp]
  exact Prod.ext rfl he

lemma compare_frames [Finite X] (K : Subgroup H) [Finite K] (a b : Equiv.Perm (H × X))
    (ha : ∀ g ∈ K, a * leftPerm H X g * a⁻¹ ∈ (diag H X).range)
    (hb : ∀ g ∈ K, b * leftPerm H X g * b⁻¹ ∈ (diag H X).range) :
    ∃ w : Equiv.Perm (H × X), b * w * a⁻¹ ∈ (diag H X).range ∧
      ∀ g ∈ K, w * leftPerm H X g = leftPerm H X g * w := by
  let f := fun e : Equiv.Perm (H × X) =>
    (MulAut.conj e).toMonoidHom.comp ((leftPerm H X).comp K.subtype)
  have hf (e : Equiv.Perm (H × X)) (g : K) (x : H × X) (h : f e g x = x) : g = 1 := by
    change e (leftPerm H X g.val (e.symm x)) = x at h
    exact Subtype.ext (leftPerm_free _ _ (e.injective (h.trans (e.apply_symm_apply x).symm)))
  obtain ⟨p,hp,fp⟩ := diag_decomp (f a) (fun g => ha g.val g.2) (hf a)
  obtain ⟨q,hq,fq⟩ := diag_decomp (f b) (fun g => hb g.val g.2) (hf b)
  obtain ⟨e,he⟩ := free_compare p q fp fq
  refine ⟨b⁻¹ * diag H X e * a,⟨e,by group⟩,?_⟩
  intro g hg
  have ht := congrArg (diag H X) (he ⟨g,hg⟩)
  rw [map_mul,map_mul,hp,hq] at ht
  change diag H X e * (a * leftPerm H X g * a⁻¹) =
    b * leftPerm H X g * b⁻¹ * diag H X e at ht
  calc
    _ = b⁻¹ * (diag H X e * (a * leftPerm H X g * a⁻¹)) * a := by group
    _ = _ := by rw [ht];group

lemma frames [Finite X] (l : LData Γ) (m : ℕ)
    (hm : ∀ x, sizeAt Γ x ≤ m → sizeAt Γ x ∣ Nat.card X) :
    ∃ a : V → Equiv.Perm (Γ × X), ∀ (g : Γ) x, sizeAt Γ x ≤ m →
      a (g • x) * leftPerm Γ X g * (a x)⁻¹ ∈ (diag Γ X).range := by
  classical
  obtain ⟨r,t,ht,hr⟩ := choose_orbit Γ V
  have hx (x : V) : ∃ e : Equiv.Perm (Γ × X), sizeAt Γ x ≤ m →
      ∀ g ∈ MulAction.stabilizer Γ x, e * leftPerm Γ X g * e⁻¹ ∈ (diag Γ X).range := by
    have := l.fin x
    by_cases h : sizeAt Γ x ≤ m
    · obtain ⟨e,he⟩ := small_frame (X := X) (MulAction.stabilizer Γ x) (hm x h)
      exact ⟨e,fun _ => he⟩
    · exact ⟨1,fun hn => (h hn).elim⟩
  choose e he using hx
  let F := leftPerm Γ X
  refine ⟨fun x => e (r x) * (F (t x))⁻¹,?_⟩
  intro g x h
  have hs : sizeAt Γ (r x) ≤ m := by
    rw [← size_move _ (t x).val (t x).2]
    exact (ht x).symm ▸ h
  have hk : (t (g • x))⁻¹ * g * t x ∈ MulAction.stabilizer Γ (r x) := by
    rw [MulAction.mem_stabilizer_iff,mul_smul,ht,mul_smul,inv_smul_eq_iff,← hr g x,ht]
  dsimp only
  rw [hr g x]
  have hw := he _ hs _ hk
  rw [map_mul,map_mul,map_inv] at hw
  simpa only [F,mul_inv_rev,inv_inv,mul_assoc] using hw

end LocalFrames

lemma edge_rule {M : Type} [Group M] (h : Regular T c n)
    (f : Γ →* M) (P : V → V → M → Prop)
    (swap : ∀ x y w, P x y w → P y x w⁻¹)
    (move : ∀ (g : Γ) x y w, P x y w → P (g • x) (g • y) (f g * w * (f g)⁻¹))
    (localRule : ∀ x y, ∃ w, P x y w ∧ ∀ g : Γ, g • x = x → g • y = y → w * f g = f g * w) :
    ∃ L : V → V → M, (∀ x y, T.Adj x y → P x y (L x y)) ∧
      (∀ x y, T.Adj x y → L y x * L x y = 1) ∧
      ∀ (g : Γ) x y, L (g • x) (g • y) * f g = f g * L x y := by
  classical
  obtain ⟨r,t,ht,hr⟩ := choose_orbit Γ (V × V)
  choose b hb hk using localRule
  let A (z : V × V) := f (t z) * b (r z).1 (r z).2 * (f (t z))⁻¹
  have ha (z : V × V) : P z.1 z.2 (A z) := by
    have hu := move (t z) _ _ _ (hb (r z).1 (r z).2)
    have h1 : t z • (r z).1 = z.1 := congrArg Prod.fst (ht z)
    have h2 : t z • (r z).2 = z.2 := congrArg Prod.snd (ht z)
    rw [h1,h2] at hu
    exact hu
  have he (g : Γ) (z : V × V) : A (g • z) = f g * A z * (f g)⁻¹ := by
    have hs : ((t (g • z))⁻¹ * g * t z) • r z = r z := by
      rw [mul_smul,ht,mul_smul,inv_smul_eq_iff,← hr g z,ht]
    have hw := hk (r z).1 (r z).2 _ (congrArg Prod.fst hs) (congrArg Prod.snd hs)
    rw [map_mul,map_mul,map_inv] at hw
    unfold A
    rw [hr]
    let d := b (r z).1 (r z).2
    calc
      _ = f (t (g • z)) * (d * ((f (t (g • z)))⁻¹ * f g * f (t z))) *
          (f (t z))⁻¹ * (f g)⁻¹ := by unfold d; group
      _ = _ := by unfold d; rw [hw];group
  refine ⟨fun x y => if c x then A (x,y) else (A (y,x))⁻¹,?_,?_,?_⟩
  · intro x y _
    dsimp only
    split
    · exact ha (x,y)
    · exact swap _ _ _ (ha (y,x))
  · intro x y hxy
    have hc := h.bip _ _ hxy
    cases ex : c x <;> cases ey : c y <;> simp_all only [Bool.false_eq_true, if_false, if_true,
      inv_mul_cancel, mul_inv_cancel, ne_eq, not_true_eq_false]
  · intro g x y
    dsimp only
    rw [show c (g • x) = c x from move_col g.val x]
    split
    · change A (g • (x,y)) * f g = _
      rw [he];group
    · change (A (g • (y,x)))⁻¹ * f g = _
      rw [he];group

lemma framed_connection (h : Regular T c n) (l : LData Γ) (m : ℕ)
    (u : V) (X : Type) [Finite X]
    (hm : ∀ x, sizeAt Γ x ≤ m → sizeAt Γ x ∣ Nat.card X) :
    ∃ (a p : V → Equiv.Perm (Γ × X)) (ρ : Γ →* Equiv.Perm (Γ × X)),
      p u = 1 ∧ (∀ g : Γ, ∀ x, ρ g = (p (g • x))⁻¹ * leftPerm Γ X g * p x) ∧
      (∀ (g : Γ) x, sizeAt Γ x ≤ m →
        a (g • x) * leftPerm Γ X g * (a x)⁻¹ ∈ (diag Γ X).range) ∧
      ∀ x y, T.Adj x y → sizeAt Γ x ≤ m → sizeAt Γ y ≤ m →
        a y * (p y * (p x)⁻¹) * (a x)⁻¹ ∈ (diag Γ X).range := by
  obtain ⟨a,ha⟩ := frames l m hm
  let K := (diag Γ X).range
  let F := leftPerm Γ X
  let P (x y : V) (w : Equiv.Perm (Γ × X)) : Prop :=
    sizeAt Γ x ≤ m → sizeAt Γ y ≤ m → a y * w * (a x)⁻¹ ∈ K
  have swap (x y : V) (w) (hw : P x y w) : P y x w⁻¹ := by
    intro hy hx
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using K.inv_mem (hw hx hy)
  have move (g : Γ) (x y : V) (w) (hw : P x y w) :
      P (g • x) (g • y) (F g * w * (F g)⁻¹) := by
    intro hx hy
    have h1 : sizeAt Γ x ≤ m := (size_move x g.val g.2) ▸ hx
    have h2 : sizeAt Γ y ≤ m := (size_move y g.val g.2) ▸ hy
    have hh := K.mul_mem (K.mul_mem (ha g y h2) (hw h1 h2)) (K.inv_mem (ha g x h1))
    simpa only [F,mul_inv_rev, inv_inv, mul_assoc,inv_mul_cancel_left] using hh
  have loc (x y : V) : ∃ w, P x y w ∧ ∀ g : Γ, g • x = x → g • y = y → w * F g = F g * w := by
    by_cases hs : sizeAt Γ x ≤ m ∧ sizeAt Γ y ≤ m
    · let S := MulAction.stabilizer Γ x ⊓ MulAction.stabilizer Γ y
      have := l.fin x
      have hf : Finite S := Finite.of_injective (inclusion (show S ≤ MulAction.stabilizer Γ x
        from inf_le_left)) (inclusion_injective _)
      obtain ⟨w,hw,hc⟩ := compare_frames S (a x) (a y)
        (fun g hg => by simpa only [show g • x = x from hg.1] using ha g x hs.1)
        (fun g hg => by simpa only [show g • y = y from hg.2] using ha g y hs.2)
      exact ⟨w, fun _ _ => hw,fun g hx hy => hc g ⟨hx,hy⟩⟩
    · exact ⟨1,fun hx hy => (hs ⟨hx,hy⟩).elim,fun g _ _ => by simp⟩
  obtain ⟨L,hL,h1,h2⟩ := edge_rule h F P swap move loc
  obtain ⟨p,hu,hp⟩ := integrate h.tree L h1 u
  have edge (x y : V) (he : T.Adj x y) : p y * (p x)⁻¹ = L x y := by rw [hp x y he];group
  obtain ⟨ρ,hρ⟩ := parallel h.tree p F (by
    intro g x y hxy
    rw [edge _ _ ((move_adj g.val).mpr hxy),edge _ _ hxy]
    exact h2 g x y)
  exact ⟨a,p,ρ,hu,hρ,ha,fun x y e => by rw [edge x y e]; exact hL x y e⟩

-- On a region with bounded stabilizers, choose local coordinates in which
-- all edge transports belong to a common finite group. Outside that region
-- extend equivariantly. The resulting action detects the stabilizer at u.
-- If it were faithful, an infinite component would inject into a finite set.
lemma lattice_not_simple (h : Regular T c n) (l : LData Γ) (u : V)
    (g : Preserving T c) (hg : g ∈ Γ) (hu : g • u = u) (hne : g ≠ 1) :
    ¬IsSimpleGroup Γ := by
  classical
  intro hs
  obtain ⟨s,hs',U,huU,hr,step⟩ := h.large l u
  obtain ⟨m,hm⟩ := (hs'.image (sizeAt Γ)).bddAbove
  have hb (x : V) (hx : x ∈ U) : sizeAt Γ x ≤ m := by
    obtain ⟨k,hk,he⟩ := hr x hx
    rw [← size_move x k hk]
    exact hm (Set.mem_image_of_mem _ he)
  let X := Fin (Nat.factorial m)
  have hx : Nonempty X := ⟨⟨0,Nat.factorial_pos m⟩⟩
  obtain ⟨a,p,ρ,hp,hρ,ha,he⟩ := framed_connection h l m u X
    (fun x hle => by rw [Nat.card_fin]; exact Nat.dvd_factorial (l.pos x) hle)
  have hin : Function.Injective ρ := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rcases (inferInstance : ρ.ker.Normal).eq_bot_or_eq_top with hh|hh
    · exact hh
    have hk : ρ ⟨g,hg⟩ = 1 := MonoidHom.mem_ker.mp (by rw [hh]; trivial)
    rw [hρ _ u,show (⟨g,hg⟩ : Γ) • u = u from hu,hp,inv_one,one_mul,mul_one] at hk
    obtain ⟨b⟩ := hx
    have ht := leftPerm_free (⟨g,hg⟩ : Γ) ((1 : Γ),b) (by rw [hk];rfl)
    exact (hne (congrArg Subtype.val ht)).elim
  let K := (diag Γ X).range
  let P := fun x => a x * p x * (a u)⁻¹ ∈ K
  have hpu : P u := by simp [P,hp]
  have next (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U)
      (hxy : T.Adj x y) (hh : P x) : P y := by
    have tt := K.mul_mem (he x y hxy (hb x hx) (hb y hy)) hh
    simpa only [P,mul_assoc,inv_mul_cancel_left] using tt
  have hinf := many_component h.tree U step P u huU hpu next
  let S := {x | x ∈ U ∧ P x}
  choose k hk hr' using (fun x : S => hr x.val x.2.1)
  let z := fun x : S => (⟨k x,hk x⟩ : Γ)
  let y := fun x : S => z x • x.val
  have hy (x : S) : y x ∈ s := hr' x
  have hw (x : S) : a (y x) * p (y x) * ρ (z x) * (a u)⁻¹ ∈ K := by
    rw [hρ (z x) x.val]
    have tt := K.mul_mem (ha (z x) x.val (hb _ x.2.1)) x.2.2
    simpa only [y,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left] using tt
  have := hs'.to_subtype
  have hf : Finite K := Finite.of_surjective (fun b : Equiv.Perm X =>
    (⟨diag Γ X b,b,rfl⟩ : K)) (by rintro ⟨_,b,rfl⟩;exact ⟨b,rfl⟩)
  let w : S → s × K := fun x => (⟨_,hy x⟩,⟨_,hw x⟩)
  apply hinf
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective w
  intro x v e
  have h1 : y x = y v := congrArg (fun t => t.1.val) e
  have h2 : a (y x) * p (y x) * ρ (z x) * (a u)⁻¹ =
      a (y v) * p (y v) * ρ (z v) * (a u)⁻¹ := congrArg (fun t => t.2.val) e
  rw [h1] at h2
  have h3 := hin (mul_left_cancel (mul_right_cancel h2))
  unfold y at h1
  rw [h3] at h1
  exact Subtype.ext (MulAction.injective (z v) h1)


section Separation

variable {W : Type} [Group W] {J C : Subgroup W}

-- The finite residual is invariant under commensuration. Once the lattice
-- is proper in the proposed simple group, we can separate any finite set.
def residual (J : Subgroup W) : Subgroup W where
  carrier := {g | ∀ B : Subgroup W, B.relIndex J ≠ 0 → g ∈ B}
  one_mem' _ _ := one_mem _
  mul_mem' hx hy B h := B.mul_mem (hx B h) (hy B h)
  inv_mem' hx B h := B.inv_mem (hx B h)

def Sep (J : Subgroup W) : Prop :=
  ∀ s : Set W, s.Finite → ∃ N, NF J N ∧ ∀ x ∈ s, x ∈ N → x = 1

lemma sep_of_simple (hc : Full J C) (hs : IsSimpleGroup C) (hne : J ≠ C) :
    Sep J := by
  classical
  have hr : residual J ≤ J := fun _ hx => hx J (by simp)
  have hn : ((residual J).subgroupOf C).Normal := by
    constructor
    intro x hx g B hb
    have hi : (cj g.val⁻¹ B).relIndex J ≠ 0 := by
      have hi' : (cj g.val⁻¹ B).relIndex (cj g.val⁻¹ J) ≠ 0 := by
        rwa [cj,cj,relIndex_map_map_of_injective _ _ (MulAut.conj g.val⁻¹).injective]
      exact relIndex_ne_zero_trans hi' ((hc _).mp (C.inv_mem g.2)).2
    have h := (mem_cj.mp (hx _ hi))
    rw [inv_inv] at h
    exact h
  have hbot : residual J = ⊥ := by
    rcases (Subgroup.isSimpleGroup_iff.mp hs).2 _ (hr.trans hc.le) hn with z|z
    · exact z
    exact (hne (le_antisymm hc.le (z ▸ hr))).elim
  intro s h
  have := h.to_subtype
  have ht (x : s) : ∃ B : Subgroup W, B.relIndex J ≠ 0 ∧ (x.val ∈ B → x.val = 1) := by
    by_cases he : x.val = 1
    · exact ⟨J,by simp,fun _ => he⟩
    by_contra! hz
    have hm : x.val ∈ residual J := fun B hb => (hz B hb).1
    exact he (mem_bot.mp (hbot ▸ hm))
  choose B hB he using ht
  obtain ⟨N,hn',hl⟩ := core_exists J (⨅ x, B x) (relIndex_iInf_ne_zero hB)
  refine ⟨N,hn',fun x hx hx' => he ⟨x,hx⟩ ?_⟩
  exact (iInf_le B (⟨x,hx⟩ : s) : (⨅ i, B i) ≤ _) (hl hx')

end Separation

lemma sep_lattice {C : Subgroup (Preserving T c)} (h : Regular T c n)
    (l : LData Γ) (hc : Full Γ C) (hs : IsSimpleGroup C)
    {g : Preserving T c} {u : V} (hg : g ∈ Γ) (hu : g • u = u) (hne : g ≠ 1) :
    Sep Γ := by
  apply sep_of_simple hc hs
  rintro rfl
  exact lattice_not_simple h l u g hg hu hne hs

lemma Sep.free (h : Sep Γ) (l : LData Γ) {s : Set V} (hs : s.Finite) :
    ∃ N, NF Γ N ∧ FreeOn N s := by
  obtain ⟨N,hN,hf⟩ := h _ (l.movers_set s hs)
  exact ⟨N,hN,fun g hg x hx hy => hf g ⟨hN.le hg,x,hx,hy⟩ hg⟩

def HasTwist (Γ : Subgroup (Preserving T c)) : Prop :=
  ∃ g ∈ Γ, g ≠ 1 ∧ ∃ x y : V, T.Adj x y ∧ g • x = x ∧ g • y = y

def ActsFreely (N : Subgroup (Preserving T c)) : Prop :=
  ∀ g ∈ N, ∀ x : V, g • x = x → g = 1

def Cofinite (N : Subgroup (Preserving T c)) : Prop :=
  ∃ s : Set V, s.Finite ∧ ∀ x : V, ∃ g ∈ N, g • x ∈ s

lemma cofinite_of_idx (h : Cofinite Γ) (idx : N.relIndex Γ ≠ 0) : Cofinite N := by
  obtain ⟨s,hs,hs'⟩ := h
  obtain ⟨F,hF,_,hf⟩ := (covers Γ N).mpr idx
  refine ⟨_,(hF.prod hs).image (fun z => z.1⁻¹ • z.2),?_⟩
  intro x
  obtain ⟨g,hg,he⟩ := hs' x
  obtain ⟨k,hk,_,hw⟩ := hf g hg
  exact ⟨_,hw,(k,g • x),⟨hk,he⟩,(mul_smul k⁻¹ g x).symm⟩

-- If every edge stabilizer is trivial, all stabilizers have order at most n.
-- Pass to a free finite cover. Parallel transport of local edge labels then
-- produces a commensurable group containing global colour permutations.
lemma free_uniform {C : Subgroup (Preserving T c)} (h : Regular T c n)
    (l : LData Γ) (hc : Full Γ C) (hs : IsSimpleGroup C) (ht : ¬ HasTwist Γ) :
    ∃ N, N.Commensurable Γ ∧ ActsFreely N ∧ Cofinite N := by
  classical
  have sm (x : V) : sizeAt Γ x ≤ n := by
    obtain ⟨e⟩ := h.deg x
    obtain ⟨y,_,_,hy,_⟩ := h.three x
    let f := fun a : MulAction.stabilizer Γ x =>
      e ⟨a.val.val • y,by
        have t := (move_adj a.val.val).mpr hy
        rwa [show a.val.val • x = x from a.2] at t⟩
    have hin : Function.Injective f := by
      intro a b he
      have h1 : a.val.val • y = b.val.val • y := congrArg Subtype.val (e.injective he)
      have h2 : a.val.val⁻¹ * b.val.val = 1 := by
        by_contra hz
        apply ht
        refine ⟨_,Γ.mul_mem (Γ.inv_mem a.val.2) b.val.2,hz,x,y,hy,?_,?_⟩
        · rw [mul_smul,show b.val.val • x = x from b.2,inv_smul_eq_iff]
          exact (show a.val.val • x = x from a.2).symm
        rw [mul_smul,← h1,inv_smul_smul]
      exact Subtype.ext (Subtype.ext (inv_mul_eq_one.mp h2))
    simpa [sizeAt] using Nat.card_le_card_of_injective f hin
  obtain ⟨s,hfin,hrep⟩ := l.reps n
  have hco : Cofinite Γ := ⟨s,hfin,fun x => hrep x (sm x)⟩
  by_cases ha : ActsFreely Γ
  · exact ⟨Γ,.refl _,ha,hco⟩
  unfold ActsFreely at ha
  push Not at ha
  obtain ⟨g,hg,x,hx,hne⟩ := ha
  have sep := sep_lattice h l hc hs hg hx hne
  obtain ⟨N,hN,hF⟩ := sep.free l hfin
  refine ⟨N,comm_le hN.le hN.fin,?_,cofinite_of_idx hco hN.fin⟩
  intro a ha v hv
  obtain ⟨k,hk,hkv⟩ := hrep v (sm v)
  have he := hF _ (hN.conj hk ha) _ hkv (by
    rw [mul_smul,inv_smul_smul,mul_smul,hv];exact hkv)
  have he' := congrArg (fun z => k⁻¹*z*k) he
  simpa [mul_assoc] using he'


structure Labels (T : SimpleGraph V) (n : ℕ) (p : V → V → Fin n) : Prop where
  inj : ∀ x y z, T.Adj x y → T.Adj x z → p x y = p x z → y = z
  onto : ∀ x i, ∃ y, T.Adj x y ∧ p x y = i

def coloring (T : SimpleGraph V) (p : V → V → Fin n) : Prop :=
  Labels T n p ∧ ∀ x y, T.Adj x y → p x y = p y x

def Permutes (T : SimpleGraph V) (c : V → Bool) (p : V → V → Fin n) :
    Subgroup (Preserving T c) where
  carrier := {g | ∃ σ : Equiv.Perm (Fin n),
    ∀ x y, T.Adj x y → p (g • x) (g • y) = σ (p x y)}
  one_mem' := ⟨1,fun _ _ _ => by simp⟩
  mul_mem' := by
    rintro g k ⟨σ,hσ⟩ ⟨τ,hτ⟩
    exact ⟨σ*τ, fun x y h => by
      rw [mul_smul,mul_smul,hσ _ _ ((move_adj k).mpr h),hτ x y h];rfl⟩
  inv_mem' := by
    rintro g ⟨σ,hσ⟩
    refine ⟨σ⁻¹,fun x y h => ?_⟩
    have ht := hσ _ _ ((move_adj g⁻¹).mpr h)
    rw [smul_inv_smul,smul_inv_smul] at ht
    exact σ.injective (by rw [← ht];simp)

lemma local_labels (h : Regular T c n) (hn : ActsFreely N) :
    ∃ l : V → V → Fin n, Labels T n l ∧ ∀ g ∈ N, ∀ x y, l (g • x) (g • y) = l x y := by
  classical
  let e := fun x => Classical.choice (h.deg x)
  obtain ⟨r,t,ht,hr⟩ := choose_orbit N V
  have hm (g : N) (x : V) : t (g • x) = g * t x := by
    have he : (t (g • x)).val⁻¹ * (g*t x).val ∈ N :=
      N.mul_mem (N.inv_mem (t _).2) (g*t x).2
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    apply hn _ he (r x)
    change ((t (g • x))⁻¹ * (g*t x)) • r x = _
    rw [mul_smul,mul_smul,ht,inv_smul_eq_iff,← hr g x,ht]
  have hl := h.lower
  let p (x y : V) := if a : T.Adj x y then e x ⟨y,a⟩ else (⟨0,by omega⟩ : Fin n)
  let l (x y : V) := p (r x) ((t x)⁻¹ • y)
  have ha (x y : V) : T.Adj (r x) ((t x)⁻¹ • y) ↔ T.Adj x y := by
    rw [← move_adj (t x).val,show (t x).val • r x = x from ht x]
    change T.Adj x (t x • ((t x)⁻¹ • y)) ↔ T.Adj x y
    rw [smul_inv_smul]
  refine ⟨l,⟨?_,?_⟩,?_⟩
  · intro x y z hy hz he
    unfold l p at he
    rw [dif_pos ((ha _ _).mpr hy),dif_pos ((ha _ _).mpr hz)] at he
    exact MulAction.injective (t x)⁻¹ (congrArg Subtype.val ((e _).injective he))
  · intro x i
    let z := (e (r x)).symm i
    refine ⟨t x • z.val,(ha x _).mp (by rw [inv_smul_smul];exact z.2),?_⟩
    unfold l p
    simp only [inv_smul_smul,dif_pos z.2]
    exact (e _).apply_symm_apply i
  · intro g hg x y
    let a : N := ⟨g,hg⟩
    change p (r (a • x)) ((t (a • x))⁻¹ • (a • y)) = l x y
    rw [hr,hm,mul_inv_rev,mul_smul,inv_smul_smul]

lemma global_labels (h : Regular T c n) (hn : ActsFreely N) :
    ∃ p : V → V → Fin n, coloring T p ∧ N ≤ Permutes T c p := by
  classical
  obtain ⟨l,hl,hi⟩ := local_labels h hn
  let a (x y : V) := Equiv.swap (l x y) (l y x)
  have hsym (x y : V) (_ : T.Adj x y) : a y x * a x y = 1 := by
    unfold a
    rw [Equiv.swap_comm (l y x),Equiv.swap_mul_self]
  obtain ⟨u⟩ := h.tree.connected.nonempty
  obtain ⟨s,_,hs⟩ := integrate h.tree a hsym u
  let p := fun x y => (s x)⁻¹ (l x y)
  refine ⟨p,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro x y z hx hy he
    exact hl.inj _ _ _ hx hy ((s x)⁻¹.injective he)
  · intro x i
    obtain ⟨y,hy,e⟩ := hl.onto x (s x i)
    exact ⟨y,hy,by simp [p,e]⟩
  · intro x y he
    unfold p
    rw [hs x y he,mul_inv_rev,Equiv.Perm.mul_apply]
    simp [a]
  · obtain ⟨ρ,hρ⟩ := voltage (A := N) h.tree s a hs
      (fun g hg x y _ => by simp only [a,hi g hg])
    intro g hg
    refine ⟨ρ ⟨g,hg⟩,?_⟩
    intro x y _
    rw [hρ ⟨g,hg⟩ x]
    simp [p,hi g hg]

lemma color_aut (h : Regular T c n) {p : V → V → Fin n} (hp : coloring T p)
    (σ : Equiv.Perm (Fin n)) (u : V) :
    ∃ g : Preserving T c, g • u = u ∧
      ∀ x y, T.Adj x y → p (g • x) (g • y) = σ (p x y) := by
  let R (x y v w : V) := T.Adj v w ∧ p v w = σ (p x y)
  have swap (x y : V) (hxy : T.Adj x y) (v w) (hr : R x y v w) : R y x w v :=
    ⟨hr.1.symm, by rw [hp.2 _ _ hr.1.symm,hp.2 _ _ hxy.symm,hr.2]⟩
  obtain ⟨f,hf,he⟩ := grow h.tree (fun _ => V) R swap
    (fun _ _ _ v => hp.1.onto v _) u u
  have hi (x y z : V) (hy : T.Adj x y) (hz : T.Adj x z) (e : f y = f z) : y = z := by
    apply hp.1.inj x y z hy hz
    apply σ.injective
    rw [← (he x y hy).2,← (he x z hz).2,e]
  have ho (x z : V) (ha : T.Adj (f x) z) : ∃ y, T.Adj x y ∧ f y = z := by
    obtain ⟨y,hy,hy'⟩ := hp.1.onto x (σ.symm (p (f x) z))
    exact ⟨y,hy,hp.1.inj _ _ _ (he x y hy).1 ha (by rw [(he x y hy).2,hy',σ.apply_symm_apply])⟩
  obtain ⟨hb,ha⟩ := local_perm h.tree f (fun _ _ e => (he _ _ e).1) hi ho
  have hc : ∀ x, c (f x) = c x := by
    apply tree_all h.tree u
    · rw [hf]
    intro x y hy hx
    have d := h.bip _ _ hy
    have d' := h.bip _ _ ((ha _ _).mpr hy)
    rw [hx] at d'
    cases e : c x <;> cases f' : c y <;> cases g : c (f y) <;> simp_all only [ne_eq,not_true_eq_false]
  exact ⟨⟨Equiv.ofBijective f hb,ha,hc⟩,hf,fun x y e => (he x y e).2⟩

lemma permutes_twist (h : Regular T c n) {p : V → V → Fin n} (hp : coloring T p) :
    HasTwist (Permutes T c p) := by
  have hl := h.lower
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have ik : i ≠ k := by simp [i,k]
  have jk : j ≠ k := by simp [j,k]
  obtain ⟨x⟩ := h.tree.connected.nonempty
  obtain ⟨y,hy,hey⟩ := hp.1.onto x i
  obtain ⟨z,hz,hez⟩ := hp.1.onto x j
  obtain ⟨g,hg,hσ⟩ := color_aut h hp (Equiv.swap j k) x
  refine ⟨g,⟨_,hσ⟩,?_,x,y,hy,hg,?_⟩
  · intro he
    have ht := hσ x z hz
    rw [he,one_smul,one_smul,hez,Equiv.swap_apply_left] at ht
    exact jk ht
  · have ht := hσ x y hy
    have hu := (move_adj g).mpr hy
    rw [hg] at hu ht
    exact hp.1.inj x _ _ hu hy (by rw [ht,hey,Equiv.swap_apply_of_ne_of_ne ij ik])


lemma permutes_fin (h : Regular T c n) {p : V → V → Fin n} (hp : coloring T p)
    (x : V) : Finite (MulAction.stabilizer (Permutes T c p) x) := by
  let A := Permutes T c p
  let S := MulAction.stabilizer A x
  have ha (g : S) : ∃ σ : Equiv.Perm (Fin n), ∀ v w, T.Adj v w →
      p (g.val.val • v) (g.val.val • w) = σ (p v w) := g.val.2
  choose f hf using ha
  apply Finite.of_injective f
  intro g k he
  apply Subtype.ext
  apply Subtype.ext
  apply perm_ext
  apply tree_all h.tree x
  · exact (show g.val.val • x = x from g.2).trans
      (show k.val.val • x = x from k.2).symm
  intro y z hyz hy
  have e1 := (move_adj g.val.val).mpr hyz
  have e2 := (move_adj k.val.val).mpr hyz
  rw [hy] at e1
  exact hp.1.inj _ _ _ e1 e2 (by rw [hf k _ _ hyz,← hy,hf g _ _ hyz,he])

lemma index_overgroup (l : LData Γ) (cof : Cofinite N) (hle : N ≤ Γ)
    (x : V) : N.relIndex Γ ≠ 0 := by
  obtain ⟨s,hs,hr⟩ := cof
  apply (covers Γ N).mp
  refine ⟨_,hs.biUnion (fun y _ => l.movers y x),?_,?_⟩
  · intro g hg
    obtain ⟨y,_,h⟩ := Set.mem_iUnion₂.mp hg
    exact h.1
  · intro g hg
    obtain ⟨k,hk,e⟩ := hr (g⁻¹ • x)
    refine ⟨g * k⁻¹,Set.mem_biUnion e ⟨Γ.mul_mem hg (Γ.inv_mem (hle hk)),?_⟩,?_⟩
    · rw [mul_smul,inv_smul_smul,smul_inv_smul]
    · have hh : (g * k⁻¹)⁻¹ * g = k := by group
      rw [hh]
      exact ⟨hle hk,hk⟩

lemma obtain_fixator {C : Subgroup (Preserving T c)} (h : Regular T c n)
    (l : LData Γ) (hc : Full Γ C) (hs : IsSimpleGroup C) :
    ∃ J, LData J ∧ Full J C ∧ Sep J ∧ HasTwist J := by
  suffices ∃ J, LData J ∧ Full J C ∧ HasTwist J by
    obtain ⟨J,d,e,k⟩ := this
    refine ⟨J,d,e,?_,k⟩
    obtain ⟨g,hg,hne,x,y,_,hx,_⟩ := k
    exact sep_lattice h d e hs hg hx hne
  by_cases ht : HasTwist Γ
  · exact ⟨Γ,l,hc,ht⟩
  obtain ⟨N,hN,hn,hf⟩ := free_uniform h l hc hs ht
  obtain ⟨p,hp,hle⟩ := global_labels h hn
  let J := Permutes T c p
  have hj : LData J := by
    obtain ⟨s,h1,h2⟩ := hf
    exact ⟨permutes_fin h hp,fun _ => ⟨s,h1,fun x _ => by
      obtain ⟨g,hg,he⟩ := h2 x
      exact ⟨g,hle hg,he⟩⟩⟩
  obtain ⟨x⟩ := h.tree.connected.nonempty
  have hh := comm_le hle (index_overgroup hj hf hle x)
  exact ⟨J,hj,hc.change (hh.symm.trans hN),permutes_twist h hp⟩


-- Choose e fixed by w and f with both endpoints moved. Separate the six
-- endpoints so that all lifts of the three edges form a matching.
abbrev Marks (V : Type) := Fin 3 → Bool → V

structure Pattern (T : SimpleGraph V) (c : V → Bool) (w : Preserving T c)
    (E : Marks V) : Prop where
  adj : ∀ i, T.Adj (E i false) (E i true)
  uniq : ∀ i j b d, E i b = E j d → i = j ∧ b = d
  fix : ∀ b, w • E 0 b = E 0 b
  move : ∀ b, w • E 1 b = E 2 b

lemma moved_pair (h : Regular T c n) (w : Preserving T c) (hw : w ≠ 1) :
    ∃ x y : V, T.Adj x y ∧ w • x ≠ x ∧ w • y ≠ y := by
  obtain ⟨x,hx⟩ : ∃ x : V, w • x ≠ x := by
    by_contra! he
    exact hw (perm_ext (fun y => (he y).trans (one_smul _ y).symm))
  obtain ⟨a,b,_,ha,hb,_,hab,_⟩ := h.three x
  by_cases h1 : w • a = a
  · by_cases h2 : w • b = b
    · have h3 := (move_adj w).mpr ha
      have h4 := (move_adj w).mpr hb
      rw [h1] at h3
      rw [h2] at h4
      have he : Walk.cons ha.symm (.cons hb .nil) = .cons h3.symm (.cons h4 .nil) := by
        apply (h.tree.existsUnique_path a b).unique
        · simp [ha.symm.ne,hb.ne,hab]
        · simp [h3.symm.ne,h4.ne,hab]
      have he' := congrArg (fun t => t.snd) he
      exact (hx (by simpa using he'.symm)).elim
    · exact ⟨x,b,hb,hx,h2⟩
  · exact ⟨x,a,ha,hx,h1⟩

lemma make_pattern (h : Regular T c n) (ht : HasTwist Γ) :
    ∃ (w : Preserving T c) (E : Marks V), w ∈ Γ ∧ Pattern T c w E := by
  obtain ⟨w,hw,hn,x,y,he,hx,hy⟩ := ht
  obtain ⟨a,b,hf,ha,hb⟩ := moved_pair h w hn
  let u := fun d : Bool => if d then y else x
  let v := fun d : Bool => if d then b else a
  let E : Marks V := ![u,v,fun d => w • v d]
  have hu : Function.Injective u := by
    intro i j e
    cases i <;> cases j <;> simp_all only [u, if_true,Bool.false_eq_true,if_false,he.ne,he.symm.ne]
  have hv : Function.Injective v := by
    intro i j e
    cases i <;> cases j <;> simp_all only [v, if_true,Bool.false_eq_true,if_false,hf.ne,hf.symm.ne]
  have fix (d : Bool) : w • u d = u d := by cases d <;> simp [u,hx,hy]
  have mv (d : Bool) : w • v d ≠ v d := by cases d <;> simp [v,ha,hb]
  have uv (d e : Bool) : u d ≠ v e := fun ht => mv e (by rw [← ht,fix])
  have uw (d e : Bool) : u d ≠ w • v e :=
    fun ht => uv d e (MulAction.injective w ((fix d).trans ht))
  have vw (d e : Bool) : v d ≠ w • v e := by
    intro eq
    have hc : c (v d) = c (v e) := (congrArg c eq).trans (move_col w _)
    have hh : d = e := by
      have hz := h.bip a b hf
      cases d <;> cases e
      · rfl
      · exact (hz hc).elim
      · exact (hz hc.symm).elim
      · rfl
    subst e
    exact mv d eq.symm
  refine ⟨w,E,hw,?_,?_,fix,fun _ => rfl⟩
  · intro i
    fin_cases i
    · exact he
    · exact hf
    · exact (move_adj w).mpr hf
  intro i j r s eq
  fin_cases i <;> fin_cases j
  · exact ⟨rfl,hu eq⟩
  · exact (uv r s eq).elim
  · exact (uw r s eq).elim
  · exact (uv s r eq.symm).elim
  · exact ⟨rfl,hv eq⟩
  · exact (vw r s eq).elim
  · exact (uw s r eq.symm).elim
  · exact (vw s r eq.symm).elim
  · exact ⟨rfl,hv (MulAction.injective w eq)⟩

variable {E : Marks V} {M : Subgroup (Preserving T c)} {w : Preserving T c}

def DisjointLifts (M : Subgroup (Preserving T c)) (E : Marks V) : Prop :=
  ∀ g ∈ M, ∀ i j b d, g • E i b = E j d → g = 1 ∧ i = j ∧ b = d

lemma choose_lifts (l : LData Γ) (sep : Sep Γ) (p : Pattern T c w E) :
    ∃ M, NF Γ M ∧ DisjointLifts M E := by
  obtain ⟨M,hM,hf⟩ := sep.free l (Set.finite_range (Function.uncurry E))
  refine ⟨M,hM,?_⟩
  intro g hg i j b d he
  have hh := hf g hg (E i b) ⟨(i,b),rfl⟩ ⟨(j,d),he.symm⟩
  rw [hh,one_smul] at he
  exact ⟨hh,p.uniq _ _ _ _ he⟩

def Hit (M : Subgroup (Preserving T c)) (E : Marks V) (i : Fin 3) (x y : V) : Prop :=
  ∃ g ∈ M, ∃ b, g • E i b = x ∧ g • E i (!b) = y

variable {i j : Fin 3} {x y z : V}

lemma Hit.base (M : Subgroup (Preserving T c)) (E : Marks V) (i : Fin 3) (b : Bool) :
    Hit M E i (E i b) (E i (!b)) :=
  ⟨1,M.one_mem,b,one_smul _ _,one_smul _ _⟩

lemma Hit.symm (h : Hit M E i x y) : Hit M E i y x := by
  obtain ⟨g,hg,b,rfl,rfl⟩ := h
  exact ⟨g,hg,!b,rfl,by rw [Bool.not_not]⟩

lemma Hit.flip : Hit M E i y x ↔ Hit M E i x y := ⟨Hit.symm,Hit.symm⟩

lemma Hit.mono (h : Hit N E i x y) (hle : N ≤ M) : Hit M E i x y := by
  obtain ⟨g,hg,b,he⟩ := h
  exact ⟨_,hle hg,b,he⟩

lemma Hit.translate (h : Hit M E i x y) (g : Preserving T c) (hg : g ∈ M) :
    Hit M E i (g • x) (g • y) := by
  obtain ⟨k,hk,b,rfl,rfl⟩ := h
  exact ⟨_,M.mul_mem hg hk,b,mul_smul _ _ _,mul_smul _ _ _⟩

lemma hit_iff {g : Preserving T c} (hg : g ∈ M) :
    Hit M E i (g • x) (g • y) ↔ Hit M E i x y :=
  ⟨fun h => by simpa using h.translate g⁻¹ (M.inv_mem hg),fun h => h.translate _ hg⟩

lemma DisjointLifts.eq (d : DisjointLifts M E)
    (h : Hit M E i x y) (k : Hit M E j x z) : i = j ∧ y = z := by
  obtain ⟨a,ha,b,rfl,rfl⟩ := h
  obtain ⟨f,hf,e,he,rfl⟩ := k
  have hs : (a⁻¹*f) • E j e = E i b := by rw [mul_smul,he,inv_smul_smul]
  obtain ⟨h1,rfl,rfl⟩ := d _ (M.mul_mem (M.inv_mem ha) hf) _ _ _ _ hs
  rw [inv_mul_eq_one.mp h1]
  exact ⟨rfl,rfl⟩

lemma DisjointLifts.mono (d : DisjointLifts M E) (hle : N ≤ M) : DisjointLifts N E :=
  fun g hg => d g (hle hg)

lemma DisjointLifts.free (d : DisjointLifts M E) (h : Hit M E i x y)
    {g : Preserving T c} (hg : g ∈ M) (he : g • x = x) : g = 1 := by
  obtain ⟨k,hk,b,rfl,rfl⟩ := h
  have hh := (d _ (M.mul_mem (M.mul_mem (M.inv_mem hk) hg) hk)
    i i b b (by rw [mul_smul,mul_smul,he,inv_smul_smul])).1
  have hh' := congrArg (fun v => k*v*k⁻¹) hh
  simpa [mul_assoc] using hh'

def cut (M : Subgroup (Preserving T c)) (E : Marks V) : SimpleGraph V where
  Adj x y := T.Adj x y ∧ ∀ i, ¬Hit M E i x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun i k => h.2 i k.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma many_cut (h : Regular T c n) (d : DisjointLifts M E) (x : V) :
    {y | (cut M E).Reachable x y}.Infinite := by
  apply many h.tree _ ⟨x,SimpleGraph.Reachable.rfl⟩
  intro v hv
  have hh (a b : V) (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b) :
      (cut M E).Adj v a ∨ (cut M E).Adj v b := by
    by_cases h1 : ∀ i, ¬Hit M E i v a
    · exact Or.inl ⟨ha,h1⟩
    push Not at h1
    obtain ⟨i,hi⟩ := h1
    exact Or.inr ⟨hb,fun j hj => hab (d.eq hi hj).2⟩
  have usePair (a b : V) (ha : (cut M E).Adj v a) (hb : (cut M E).Adj v b) (hab : a ≠ b) :
      ∃ y ∈ {y | (cut M E).Reachable x y}, ∃ z ∈ {y | (cut M E).Reachable x y},
        T.Adj v y ∧ T.Adj v z ∧ y ≠ z :=
    ⟨a,SimpleGraph.Reachable.trans hv ha.reachable,b,SimpleGraph.Reachable.trans hv hb.reachable,
     ha.1,hb.1,hab⟩
  obtain ⟨a,b,k,ha,hb,hk,hab,hak,hbk⟩ := h.three v
  rcases hh a b ha hb hab with h1|h1
  · rcases hh b k hb hk hbk with h2|h2
    · exact usePair a b h1 h2 hab
    · exact usePair a k h1 h2 hak
  · rcases hh a k ha hk hak with h2|h2
    · exact usePair a b h2 h1 hab
    · exact usePair b k h1 h2 hbk

lemma cut_move {g : Preserving T c} (hg : g ∈ M) (r : (cut M E).Reachable x y) :
    (cut M E).Reachable (g • x) (g • y) := by
  refine walk_all (cut M E) (fun v => (cut M E).Reachable (g • x) (g • v))
    SimpleGraph.Reachable.rfl ?_ r
  intro v z e hv
  exact hv.trans (SimpleGraph.Adj.reachable (G := cut M E)
    ⟨(move_adj g).mpr e.1,fun i hi => e.2 i ((hit_iff hg).mp hi)⟩)

lemma side_symmetry (h : Regular T c n) (l : LData Γ)
    (hM : NF Γ M) (d : DisjointLifts M E) (x : V) :
    ∃ g ∈ M, g ≠ 1 ∧ (cut M E).Reachable x (g • x) := by
  by_contra! hh
  apply many_cut h d x
  apply l.sparse hM.fin
  intro g hg y hy hgy
  by_contra hn
  exact hh _ hg hn (SimpleGraph.Reachable.trans hgy (cut_move hg hy).symm)

lemma hit_shift (d : DisjointLifts M E) (hle : N ≤ M)
    {g : Preserving T c} (hg : g ∈ M) (i j : Fin 3) (b : Bool) :
    Hit N E j (g • E i b) (g • E i (!b)) ↔ g ∈ N ∧ i = j := by
  constructor
  · rintro ⟨k,hk,a,he,_⟩
    have hh : (g⁻¹*k) • E j a = E i b := by rw [mul_smul,he,inv_smul_smul]
    obtain ⟨h1,h2,_⟩ := d _ (M.mul_mem (M.inv_mem hg) (hle hk)) _ _ _ _ hh
    exact ⟨(inv_mul_eq_one.mp h1).symm ▸ hk,h2.symm⟩
  · rintro ⟨hk,rfl⟩
    exact ⟨g,hk,b,rfl,rfl⟩

lemma fixed_on_cut {X : Type} {p : V → X}
    (hp : ∀ x y, (cut M E).Adj x y → p y = p x)
    (r : (cut M E).Reachable x y) : p y = p x :=
  walk_all (cut M E) (fun v => p v = p x) rfl
    (fun _ _ ha hx => (hp _ _ ha).trans hx) r

-- The two sides of a marked edge have nontrivial symmetries. A potential
-- which flips only across this single edge shows that they do not commute.
lemma sides_differ (h : Regular T c n) (pat : Pattern T c w E)
    (d : DisjointLifts M E) (i : Fin 3)
    {a b : Preserving T c} (ha : a ∈ M) (hb : b ∈ M) (ha' : a ≠ 1) (hb' : b ≠ 1)
    (ra : (cut M E).Reachable (E i false) (a • E i false))
    (rb : (cut M E).Reachable (E i true) (b • E i true)) :
    a*b ≠ b*a := by
  classical
  let X := E i false
  let Y := E i true
  let flip : Equiv.Perm Bool := Equiv.swap false true
  let L (x y : V) := if Hit (⊥ : Subgroup (Preserving T c)) E i x y then flip else 1
  have hl (x y : V) (_ : T.Adj x y) : L y x * L x y = 1 := by
    unfold L
    rw [Hit.flip (x := x) (y := y)]
    split <;> simp [flip]
  obtain ⟨p,hp,he⟩ := integrate h.tree L hl X
  have hz : p Y ≠ p X := by
    rw [he X Y (pat.adj i),hp,mul_one,show L X Y = flip from if_pos (Hit.base _ _ i false)]
    intro hh
    exact Bool.false_ne_true (by simpa [flip] using (DFunLike.congr_fun hh false).symm)
  have hc (x y : V) (ht : (cut M E).Adj x y) : p y = p x := by
    rw [he x y ht.1]
    have hn : ¬Hit (⊥ : Subgroup (Preserving T c)) E i x y :=
      fun k => ht.2 i (k.mono bot_le)
    simp [L,hn]
  have hz' {g : Preserving T c} (hg : g ∈ M) (hg' : g ≠ 1) : p (g • Y) = p (g • X) := by
    rw [he (g • X) (g • Y) ((move_adj g).mpr (pat.adj i))]
    have ht : ¬ Hit (⊥ : Subgroup (Preserving T c)) E i (g • X) (g • Y) :=
      fun e => hg' (mem_bot.mp ((hit_shift d bot_le hg i i false).mp e).1)
    simp [L,ht]
  have haY : p ((a*b) • Y) = p X := by
    rw [mul_smul]
    exact (fixed_on_cut hc (cut_move ha rb)).trans ((hz' ha ha').trans (fixed_on_cut hc ra))
  have hbX : p ((b*a) • X) = p Y := by
    rw [mul_smul]
    exact (fixed_on_cut hc (cut_move hb ra)).trans ((hz' hb hb').symm.trans (fixed_on_cut hc rb))
  have hab : a*b ≠ 1 := by
    intro e
    rw [e,one_smul] at haY
    exact hz haY
  intro e
  rw [← e] at hbX
  exact hz (hbX.symm.trans ((hz' (M.mul_mem ha hb) hab).symm.trans haY))

lemma NF.inter (hM : NF Γ M) (hN : NF Γ N) : NF Γ (M ⊓ N) :=
  NF.mk' (inf_le_left.trans hM.le) (fun _ hx _ hy =>
    ⟨hM.conj hx hy.1,hN.conj hx hy.2⟩) (relIndex_inf_ne_zero hM.fin hN.fin)

lemma avoid_crossing (hN : NF Γ N) {a b : Preserving T c}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : a⁻¹ * b⁻¹ * a * b ∉ N) (k : ℕ) :
    (a*b)^k*a ∉ N := by
  intro hk
  apply hc
  have hr := Γ.mul_mem ha hb
  let r := a*b
  have hh := N.mul_mem (N.inv_mem hk) (hN.conj (Γ.inv_mem hr) hk)
  have h1 : (r^k * a)⁻¹ * (r⁻¹ * (r^k*a) * (r⁻¹)⁻¹) = a⁻¹ * b⁻¹ * a * b := by
    calc
      _ = a⁻¹ * ((r^k)⁻¹ * (r⁻¹ * r^k)) * a * r := by group
      _ = a⁻¹ * r⁻¹ * a * r := by
        rw [show r⁻¹ * r^k = r^k * r⁻¹ from (Commute.refl r).inv_left.pow_right k |>.eq,
          inv_mul_cancel_left]
      _ = _ := by unfold r;group
  exact h1 ▸ hh

def Bridges (N : Subgroup (Preserving T c)) (E : Marks V) : Prop :=
  ∀ i, ∃ g ∈ N, (cut N E).Reachable (E i false) (g • E i true)

-- Avoid the commutator in a smaller normal subgroup N. Follow alternating
-- translates until the first positive power of ab in N. No intermediate
-- translate of the marked edge is an N translate. In the quotient this
-- connects the endpoints without using any of the three marked edges.
lemma build_bridge (pat : Pattern T c w E) (d : DisjointLifts M E)
    (hM : NF Γ M) (hN : NF Γ N) (hle : N ≤ M) (i : Fin 3)
    {a b : Preserving T c} (ha : a ∈ M) (hb : b ∈ M)
    (ra : (cut M E).Reachable (E i false) (a • E i false))
    (rb : (cut M E).Reachable (E i true) (b • E i true))
    (hc : a⁻¹ * b⁻¹ * a * b ∉ N) :
    ∃ g ∈ N, (cut N E).Reachable (E i false) (g • E i true) := by
  classical
  let r := a*b
  let X := E i false
  let Y := E i true
  have hr : r ∈ M := M.mul_mem ha hb
  have hm : cut M E ≤ cut N E :=
    fun _ _ h => ⟨h.1,fun j he => h.2 j (he.mono hle)⟩
  have adj (g : Preserving T c) (hg : g ∈ M) (hng : g ∉ N) :
      (cut N E).Adj (g • X) (g • Y) :=
    ⟨(move_adj g).mpr (pat.adj i),fun j he =>
      hng ((hit_shift d hle hg i j false).mp he).1⟩
  have walk (k : ℕ) : (cut N E).Reachable (r^k • X) (r^(k+1) • Y) := by
    have hk := M.pow_mem hr k
    have hka := M.mul_mem hk ha
    have e := (adj _ hka (avoid_crossing hN (hM.le ha) (hM.le hb) hc k)).reachable
    have e1 := (cut_move hk ra).mono hm
    have e2 := (cut_move hka rb).mono hm
    rw [pow_succ,show r^k * r = r^k * a * b from (mul_assoc _ _ _).symm,
      mul_smul (r^k*a) b]
    rw [mul_smul (r^k) a] at e
    rw [mul_smul (r^k) a] at e2
    exact e1.trans (e.trans e2)
  obtain ⟨k,hk,_,hk'⟩ := exists_pow_mem_of_relIndex_ne_zero hN.fin (hM.le hr)
  have ex : ∃ m : ℕ, r^(m+1) ∈ N := ⟨k-1,by rw [Nat.sub_add_cancel hk];exact hk'.1⟩
  let m := Nat.find ex
  have earlier (j : ℕ) (hj : j < m) : r^(j+1) ∉ N := Nat.find_min ex hj
  have upto (j : ℕ) (hj : j ≤ m) : (cut N E).Reachable X (r^j • X) := by
    induction j with
    | zero => simp
    | succ j ih =>
      exact ((ih (by omega)).trans (walk j)).trans
        (adj _ (M.pow_mem hr _) (earlier j hj)).symm.reachable
  exact ⟨_,Nat.find_spec ex,(upto m le_rfl).trans (walk m)⟩

lemma choose_bridges (h : Regular T c n) (l : LData Γ) (sep : Sep Γ)
    (pat : Pattern T c w E) : ∃ N, NF Γ N ∧ DisjointLifts N E ∧ Bridges N E := by
  obtain ⟨M,hM,d⟩ := choose_lifts l sep pat
  choose a ha ha' ra using (fun i => side_symmetry h l hM d (E i false))
  choose b hb hb' rb using (fun i => side_symmetry h l hM d (E i true))
  let comm := fun i => (a i)⁻¹ * (b i)⁻¹ * a i * b i
  obtain ⟨L,hL,hex⟩ := sep _ (Set.finite_range comm)
  let N := M ⊓ L
  have hN : NF Γ N := hM.inter hL
  have hle : N ≤ M := inf_le_left
  refine ⟨N,hN,d.mono hle,fun i =>
    build_bridge pat d hM hN hle i (ha i) (hb i) (ra i) (rb i) ?_⟩
  intro hc
  have ht := hex _ ⟨i,rfl⟩ hc.2
  have hs := sides_differ h pat d i (ha i) (hb i) (ha' i) (hb' i) (ra i) (rb i)
  apply hs
  apply Eq.symm
  apply inv_mul_eq_one.mp
  simpa [comm,mul_assoc] using ht

lemma all_voltages (h : Regular T c n) (br : Bridges N E)
    (p : V → P5) (r : V) (hp : p r = 1)
    (hz : ∀ x y, (cut N E).Adj x y → p y = p x)
    (ρ : N →* P5) (eqv : ∀ (g : N) x, ρ g = (p (g.val • x))⁻¹ * p x) :
    ∀ x, p x ∈ ρ.range := by
  have stable (g : Preserving T c) (hg : g ∈ N) (v : V) :
      p (g • v) ∈ ρ.range ↔ p v ∈ ρ.range := by
    have ht : (p (g • v))⁻¹ * p v ∈ ρ.range := ⟨⟨g,hg⟩,eqv ⟨g,hg⟩ v⟩
    have e := ρ.range.mul_mem_cancel_right ht (y := p (g • v))
    simpa using e.symm
  have base (i : Fin 3) : p (E i false) ∈ ρ.range ↔ p (E i true) ∈ ρ.range := by
    obtain ⟨g,hg,hr⟩ := br i
    rw [← fixed_on_cut hz hr]
    exact stable _ hg _
  apply tree_all h.tree r
  · rw [hp];exact one_mem _
  intro v u hv hv'
  by_cases hm : ∀ i, ¬Hit N E i v u
  · rwa [fixed_on_cut hz (SimpleGraph.Adj.reachable (G := cut N E) ⟨hv,hm⟩)]
  push Not at hm
  obtain ⟨i,g,hg,b,rfl,rfl⟩ := hm
  apply (stable _ hg _).mpr
  have h' := (stable _ hg _).mp hv'
  cases b
  · exact (base i).mp h'
  · exact (base i).mpr h'


noncomputable def label (N : Subgroup (Preserving T c)) (E : Marks V)
    (t : Bool) (x y : V) : P5 := by
  classical
  exact if Hit N E 0 x y then aa else
    if t then (if Hit N E 1 x y then bb else if Hit N E 2 x y then dd else 1)
    else (if Hit N E 1 x y then cc else 1)

lemma label_sym (N : Subgroup (Preserving T c)) (E : Marks V) (t : Bool) (x y : V) :
    label N E t y x = label N E t x y := by
  unfold label
  rw [Hit.flip (x := x) (y := y) (i := 0),Hit.flip (x := x) (y := y) (i := 1),
    Hit.flip (x := x) (y := y) (i := 2)] 

lemma label_move (E : Marks V) (t : Bool) {g : Preserving T c} (hg : g ∈ N) (x y : V) :
    label N E t (g • x) (g • y) = label N E t x y := by
  unfold label
  rw [hit_iff (i := 0) hg,hit_iff (i := 1) hg,hit_iff (i := 2) hg]

lemma label_inv (N : Subgroup (Preserving T c)) (E : Marks V) (t : Bool) (x y : V) :
    label N E t y x * label N E t x y = 1 := by
  have h1 : aa * aa = 1 := by ext i; fin_cases i <;> rfl
  have h2 : bb * bb = 1 := by ext i; fin_cases i <;> rfl
  have h3 : dd * dd = 1 := by ext i; fin_cases i <;> rfl
  have h4 : cc * cc = 1 := by ext i; fin_cases i <;> rfl
  rw [label_sym]
  unfold label
  split_ifs <;> simp [h1,h2,h3,h4]

structure System (N : Subgroup (Preserving T c)) (E : Marks V)
    (t : Bool) (r : V) (p : V → P5) (ρ : N →* P5) : Prop where
  start : p r = 1
  next : ∀ x y, T.Adj x y → p y = label N E t x y * p x
  equiv : ∀ (g : N) x, ρ g = (p (g.val • x))⁻¹ * p x

lemma system_exists (h : Regular T c n) (N : Subgroup (Preserving T c)) (E : Marks V)
    (t : Bool) (r : V) : ∃ p ρ, System N E t r p ρ := by
  obtain ⟨p,hp,hp'⟩ := integrate h.tree (label N E t) (fun x y _ => label_inv N E t x y) r
  obtain ⟨ρ,hρ⟩ := voltage (A := N) h.tree p (label N E t) hp'
    (fun _ hg x y _ => label_move E t hg x y)
  exact ⟨p,ρ,hp,hp',hρ⟩

variable {r : V} {p q : V → P5} {ρ τ : N →* P5}

lemma System.small (h : Regular T c n) (s : System N E false r p ρ) :
    Balance N (fixSheet N ρ) 0 := by
  have hq : ∀ x, p x ∈ Set.range twoForms := by
    apply tree_all h.tree r
    · rw [s.start];exact twoForms_one
    intro x y hxy hx
    rw [s.next _ _ hxy]
    simp only [label,Bool.false_eq_true,if_false]
    split_ifs
    · exact twoForms_a hx
    · exact twoForms_c hx
    · rwa [one_mul]
  apply fix_bal_small
  intro g
  have he := s.equiv g⁻¹ r
  rw [map_inv,s.start,mul_one] at he
  rw [inv_injective he]
  exact hq _

lemma System.big (h : Regular T c n) (pat : Pattern T c w E) (d : DisjointLifts N E)
    (br : Bridges N E) (s : System N E true r q τ) : Balance N (fixSheet N τ) 1 := by
  have hz (x y : V) (hxy : (cut N E).Adj x y) : q y = q x := by
    rw [s.next _ _ hxy.1]
    simp [label,hxy.2]
  have all := all_voltages h br q r s.start hz τ s.equiv
  have inc (i : Fin 3) : label N E true (E i false) (E i true) ∈ τ.range := by
    have H := τ.range.mul_mem (all (E i true)) (τ.range.inv_mem (all (E i false)))
    rwa [s.next _ _ (pat.adj i),mul_inv_cancel_right] at H
  have inj (i j : Fin 3) : Hit N E j (E i false) (E i true) ↔ i = j := by
    constructor
    · intro ht
      exact (d.eq (Hit.base N E i false) ht).1
    · rintro rfl
      exact Hit.base _ _ _ false
  apply fix_bal_big
  apply MonoidHom.range_eq_top.mp
  apply gen_top
  · simpa [label,inj] using inc 0
  · simpa [label,inj] using inc 1
  · simpa [label,inj] using inc 2

lemma System.fix_iff {t : Bool} (s : System N E t r p ρ)
    {g : Preserving T c} (hg : g ∈ N) : g ∈ fixSheet N ρ ↔ p (g • r) 0 = 0 := by
  rw [mem_fix hg,s.equiv ⟨g,hg⟩ r,s.start,mul_one]
  change (p (g • r)).symm 0 = 0 ↔ _
  rw [Equiv.symm_apply_eq,eq_comm]

lemma System.fixed {t : Bool} (s : System N E t r p ρ)
    {g : Preserving T c} (hg : g ∈ fixSheet N ρ) (x : V) :
    p (g • x) 0 = p x 0 := by
  have hn : g ∈ N := lift_le _ hg
  have hi := (mem_fix hn).mp hg
  rw [s.equiv ⟨g,hn⟩ x,Equiv.Perm.mul_apply] at hi
  exact ((p (g • x)).symm_apply_eq.mp hi).symm


def high (i : Sheet) : Bool := decide (3 ≤ i.val)
def twist (w : Preserving T c) (i : Sheet) := if high i then w else 1

-- A local permutation belongs to N on sheets 0, 1, 2 and to Nw on 3, 4.
-- Only e changes the block. At each lift of e we may change the permutation
-- while agreeing at both endpoints, since w fixes e pointwise.
def Chart (N : Subgroup (Preserving T c)) (w : Preserving T c)
    (s : Sheet) (g : Preserving T c) : Prop := g * (twist w s)⁻¹ ∈ N

lemma twist_mem (hw : w ∈ Γ) (s : Sheet) : twist w s ∈ Γ := by
  unfold twist
  split
  · exact hw
  · exact Γ.one_mem

lemma Chart.left {s : Sheet} {g k : Preserving T c} (hg : Chart N w s g) (hk : k ∈ N) :
    Chart N w s (k*g) := by
  unfold Chart
  rw [mul_assoc]
  exact N.mul_mem hk hg

lemma Chart.right {s : Sheet} {g k : Preserving T c}
    (hg : Chart N w s g) (hn : NF Γ N) (hw : w ∈ Γ) (hk : k ∈ N) :
    Chart N w s (g*k) := by
  unfold Chart at *
  have h := N.mul_mem hg (hn.conj (twist_mem hw s) hk)
  simpa only [mul_assoc,inv_mul_cancel_left] using h

lemma chart_zero (N : Subgroup (Preserving T c)) (w : Preserving T c)
    (k : Preserving T c) : Chart N w 0 k ↔ k ∈ N := by
  simp [Chart,twist,high]

lemma chart_unique (hn : NF Γ N) (hw : w ∈ Γ) (d : DisjointLifts N E)
    (hx : Hit N E 0 x y) {s : Sheet} {g k : Preserving T c}
    (hg : Chart N w s g) (hk : Chart N w s k) (he : g • x = k • x) : g = k := by
  have hm : k⁻¹ * g ∈ N := by
    have hh := hn.conj (Γ.inv_mem (twist_mem hw s)) (N.mul_mem (N.inv_mem hk) hg)
    simpa [mul_assoc] using hh
  have e := d.free hx hm (by rw [mul_smul,he,inv_smul_smul])
  exact (inv_mul_eq_one.mp e).symm

lemma chart_change (hn : NF Γ N) (hw : w ∈ Γ) (pat : Pattern T c w E)
    (hx : Hit N E 0 x y) {s : Sheet} {g : Preserving T c}
    (hg : Chart N w s g) (j : Sheet) :
    ∃ k, Chart N w j k ∧ g • x = k • x ∧ g • y = k • y := by
  obtain ⟨a,ha,b,rfl,rfl⟩ := hx
  have ht (i : Sheet) (v : Bool) : twist w i • E 0 v = E 0 v := by
    unfold twist
    split
    · exact pat.fix _
    · exact one_smul _ _
  let z := g*a*(twist w s)⁻¹
  have hz : z ∈ N := hg.right hn hw ha
  have he : Chart N w j (z * twist w j) := by
    unfold Chart
    rwa [mul_inv_cancel_right]
  refine ⟨_,he.right hn hw (N.inv_mem ha),?_,?_⟩
  all_goals
    rw [mul_smul,inv_smul_smul,mul_smul,ht]
    unfold z
    rw [mul_smul,inv_smul_eq_iff.mpr (ht _ _).symm,mul_smul]

lemma shift_hit (hn : NF Γ N) (hw : w ∈ Γ) (i j : Fin 3)
    (h : ∀ b, w • E i b = E j b) :
    Hit N E j (w • x) (w • y) ↔ Hit N E i x y := by
  constructor
  · rintro ⟨a,ha,b,hx,hy⟩
    refine ⟨_,hn.conj (Γ.inv_mem hw) ha,b,?_,?_⟩
    · rw [inv_inv,mul_smul,h,mul_smul,hx,inv_smul_smul]
    · rw [inv_inv,mul_smul,h,mul_smul,hy,inv_smul_smul]
  · rintro ⟨a,ha,b,rfl,rfl⟩
    refine ⟨_,hn.conj hw ha,b,?_,?_⟩
    all_goals rw [← h,mul_smul,inv_smul_smul,mul_smul]

lemma label_chart (hn : NF Γ N) (hw : w ∈ Γ) (pat : Pattern T c w E)
    (d : DisjointLifts N E) {g : Preserving T c} (s : Sheet) (hg : Chart N w s g)
    (x y : V) :
    label N E true (g • x) (g • y) s = label N E false x y s := by
  classical
  have he : g = g * (twist w s)⁻¹ * twist w s := by group
  conv => lhs; rw [he, mul_smul _ (twist w s) x, mul_smul _ (twist w s) y, label_move E true hg]
  unfold twist
  cases eh : high s
  · have hbb : bb s = cc s := by fin_cases s <;> first | rfl | contradiction
    have hdd : dd s = s := by fin_cases s <;> first | rfl | contradiction
    simp only [Bool.false_eq_true,if_false,one_smul]
    unfold label
    simp only [if_true,Bool.false_eq_true,if_false]
    split_ifs <;> first | rfl | exact hbb | exact hdd
  · have hbb : bb s = s := by fin_cases s <;> first | rfl | contradiction
    have hdd : dd s = cc s := by fin_cases s <;> first | rfl | contradiction
    simp only [if_true]
    have h0 := shift_hit (x := x) (y := y) hn hw 0 0 pat.fix
    have h2 := shift_hit (x := x) (y := y) hn hw 1 2 pat.move
    unfold label
    rw [h0,h2]
    have no : Hit N E 1 (w • x) (w • y) → ¬Hit N E 1 x y :=
      fun l r => (by decide : (1 : Fin 3) ≠ 2) (d.eq l (h2.mpr r)).1
    simp only [if_true,Bool.false_eq_true,if_false]
    split_ifs <;> first | rfl | exact hbb | exact hdd | solve_by_elim

lemma same_block (N : Subgroup (Preserving T c)) (E : Marks V) (x y : V)
    (hn : ¬Hit N E 0 x y) (s : Sheet) :
    high (label N E false x y s) = high s := by
  simp only [label,if_neg hn,Bool.false_eq_true,if_false]
  split
  · fin_cases s <;> rfl
  · rfl

structure Switching (N : Subgroup (Preserving T c)) (w : Preserving T c)
    (E : Marks V) (r : V) (p : V → P5) (k : V → Preserving T c) : Prop where
  start : k r = 1
  valid : ∀ x, Chart N w (p x 0) (k x)
  agree : ∀ x y, T.Adj x y → k x • y = k y • y
  const : ∀ x y, T.Adj x y → ¬Hit N E 0 x y → k x = k y

lemma build_switch (h : Regular T c n) (hn : NF Γ N) (hw : w ∈ Γ)
    (pat : Pattern T c w E) (s : System N E false r p ρ) :
    ∃ k, Switching N w E r p k := by
  let D := fun x => {g // Chart N w (p x 0) g}
  let R := fun (x y : V) (g : D x) (a : D y) =>
    g.val • x = a.val • x ∧ g.val • y = a.val • y ∧ (¬Hit N E 0 x y → g.val = a.val)
  have swap (x y : V) (_ : T.Adj x y) (g : D x) (a : D y) (he : R x y g a) : R y x a g :=
    ⟨he.2.1.symm,he.1.symm,fun hy => (he.2.2 (fun t => hy t.symm)).symm⟩
  have step (x y : V) (hxy : T.Adj x y) (g : D x) : ∃ a : D y, R x y g a := by
    by_cases hx : Hit N E 0 x y
    · obtain ⟨z,hz,hx',hy'⟩ := chart_change hn hw pat hx g.2 (p y 0)
      exact ⟨⟨z,hz⟩,hx',hy',fun t => (t hx).elim⟩
    · have hh : high (p y 0) = high (p x 0) := by
        rw [s.next x y hxy,Equiv.Perm.mul_apply,same_block N E x y hx]
      have hz : Chart N w (p y 0) g.val := by
        unfold Chart twist
        rw [hh]
        exact g.2
      exact ⟨⟨g.val,hz⟩,rfl,rfl,fun _ => rfl⟩
  have hid : Chart N w (p r 0) 1 := by
    rw [s.start]
    exact (chart_zero N w 1).mpr N.one_mem
  obtain ⟨a,ha,he⟩ := grow h.tree D R swap step r ⟨1,hid⟩
  exact ⟨fun x => (a x).val,congrArg Subtype.val ha,fun x => (a x).2,
    fun x y e => (he x y e).2.1,fun x y e => (he x y e).2.2⟩

variable {k : V → Preserving T c}

lemma Switching.aut (s : Switching N w E r p k) (h : Regular T c n) :
    ∃ F : Preserving T c, ∀ x, F • x = k x • x := by
  let f := fun x => k x • x
  have ha (x y : V) (he : T.Adj x y) : T.Adj (f x) (f y) := by
    unfold f
    rw [← s.agree x y he]
    exact (move_adj _).mpr he
  have hi (x y z : V) (hy : T.Adj x y) (hz : T.Adj x z) (e : f y = f z) : y = z :=
    MulAction.injective (k x) ((s.agree x y hy).trans (e.trans (s.agree x z hz).symm))
  have ho (x z : V) (he : T.Adj (f x) z) : ∃ y, T.Adj x y ∧ f y = z := by
    have ht : T.Adj x ((k x)⁻¹ • z) :=
      (move_adj (k x)).mp (by rw [smul_inv_smul];exact he)
    exact ⟨_,ht,(s.agree _ _ ht).symm.trans (smul_inv_smul (k x) z)⟩
  obtain ⟨hb,hg⟩ := local_perm h.tree f ha hi ho
  exact ⟨⟨Equiv.ofBijective f hb,hg,fun x => move_col (k x) x⟩,fun _ => rfl⟩

variable {F : Preserving T c}

lemma Switching.sheets (sw : Switching N w E r p k) (h : Regular T c n)
    (hn : NF Γ N) (hw : w ∈ Γ) (pat : Pattern T c w E) (d : DisjointLifts N E)
    (s : System N E false r p ρ) (t : System N E true r q τ)
    (hf : ∀ x, F • x = k x • x) : ∀ x, q (F • x) 0 = p x 0 := by
  apply tree_all h.tree r
  · rw [hf,sw.start,one_smul,s.start,t.start]
  intro x y he hx
  rw [t.next _ _ ((move_adj F).mpr he),s.next _ _ he,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hx]
  rw [hf x,hf y,← sw.agree x y he]
  exact label_chart hn hw pat d _ (sw.valid x) x y

lemma Switching.compat (sw : Switching N w E r p k) (h : Regular T c n)
    (hn : NF Γ N) (hw : w ∈ Γ) (d : DisjointLifts N E)
    (s : System N E false r p ρ)
    {a : Preserving T c} (ha : a ∈ fixSheet N ρ) :
    ∃ b ∈ N, ∀ x : V, k (a • x) * a = b * k x := by
  have han : a ∈ N := lift_le _ ha
  have hc : Chart N w 0 (k (a • r)) := by
    have hv := sw.valid (a • r)
    rwa [(s.fix_iff han).mp ha] at hv
  let b := k (a • r) * a
  have hb : b ∈ N := N.mul_mem ((chart_zero _ _ _).mp hc) han
  refine ⟨b,hb,?_⟩
  apply tree_all h.tree r
  · rw [sw.start,mul_one]
  intro x y e hx
  have he := (move_adj a).mpr e
  by_cases mark : Hit N E 0 x y
  · have h1 := (sw.valid (a • y)).right hn hw han
    rw [s.fixed ha] at h1
    have h2 := (sw.valid y).left hb
    apply chart_unique hn hw d mark.symm h1 h2
    calc
      _ = k (a • x) • (a • y) := by rw [mul_smul,sw.agree _ _ he]
      _ = _ := by rw [← mul_smul,hx,mul_smul,sw.agree _ _ e,mul_smul b (k y) y]
  · rw [← sw.const _ _ e mark,← sw.const _ _ he (mt (hit_iff han).mp mark)]
    exact hx

-- For the forward inclusion propagate compatibility from the root.
-- For the reverse inclusion match the image of the root, whose stabilizer
-- in N is trivial.
lemma Switching.conjugate (sw : Switching N w E r p k) (h : Regular T c n)
    (hn : NF Γ N) (hw : w ∈ Γ) (pat : Pattern T c w E) (d : DisjointLifts N E)
    (s : System N E false r p ρ) (t : System N E true r q τ)
    (hf : ∀ x, F • x = k x • x) (hr : r = E 0 false) :
    cj F (fixSheet N ρ) = fixSheet N τ := by
  have sh := sw.sheets h hn hw pat d s t hf
  have fr : F • r = r := by rw [hf,sw.start,one_smul]
  have incl : cj F (fixSheet N ρ) ≤ fixSheet N τ := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,he⟩ := sw.compat h hn hw d s ha
    have hab : F * a = b * F := by
      apply perm_ext
      intro x
      rw [mul_smul,hf,← mul_smul,he,mul_smul,mul_smul,hf]
    change F * a * F⁻¹ ∈ fixSheet N τ
    rw [hab,mul_inv_cancel_right]
    apply (t.fix_iff hb).mpr
    have hbr : b • r = F • (a • r) := by rw [← mul_smul,hab,mul_smul,fr]
    rw [hbr,sh]
    exact (s.fix_iff (lift_le _ ha)).mp ha
  refine le_antisymm incl ?_
  intro b hb
  have hbn : b ∈ N := lift_le _ hb
  let x := F⁻¹ • (b • r)
  have fx : F • x = b • r := smul_inv_smul _ _
  have hx : p x 0 = 0 := by rw [← sh,fx]; exact (t.fix_iff hbn).mp hb
  have hk := sw.valid x
  rw [hx,chart_zero] at hk
  let a := (k x)⁻¹ * b
  have han : a ∈ N := N.mul_mem (N.inv_mem hk) hbn
  have ar : a • r = x := by
    unfold a
    rw [mul_smul,← fx,hf,inv_smul_smul]
  have ha : a ∈ fixSheet N ρ := (s.fix_iff han).mpr (by rw [ar]; exact hx)
  have hc : F * a * F⁻¹ ∈ cj F (fixSheet N ρ) := ⟨a,ha,rfl⟩
  have hc' : F * a * F⁻¹ ∈ N := lift_le _ (incl hc)
  have hfix : (b⁻¹ * (F * a * F⁻¹)) • r = r := by
    rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr fr.symm,mul_smul,ar,fx,inv_smul_smul]
  have hm : Hit N E 0 r (E 0 true) := hr.symm ▸ Hit.base N E 0 false
  have hh := d.free hm (N.mul_mem (N.inv_mem hbn) hc') hfix
  rwa [inv_mul_eq_one.mp hh]

lemma twist_obstruction {C : Subgroup (Preserving T c)}
    (h : Regular T c n) (l : LData Γ) (hc : Full Γ C) (hs : IsSimpleGroup C)
    (sep : Sep Γ) (ht : HasTwist Γ) : False := by
  obtain ⟨w,E,hw,pat⟩ := make_pattern h ht
  obtain ⟨N,hn,d,br⟩ := choose_bridges h l sep pat
  let r := E 0 false
  obtain ⟨p,ρ,s⟩ := system_exists h N E false r
  obtain ⟨q,τ,t⟩ := system_exists h N E true r
  obtain ⟨k,sw⟩ := build_switch h hn hw pat s
  obtain ⟨F,hf⟩ := sw.aut h
  have he := sw.conjugate h hn hw pat d s t hf rfl
  have h0 := s.small h
  have h1 := t.big h pat d br
  rw [← he] at h1
  have hnb : N ≠ ⊥ := by
    intro hz
    have hi := l.sparse hn.fin Set.univ (fun g hg _ _ _ => mem_bot.mp (hz ▸ hg))
    exact (Set.infinite_univ_iff.mpr h.infinite) hi
  exact obstruction hs (hc.change (comm_le hn.le hn.fin)) hnb h0 h1

end TreeObstruction

open TreeObstruction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344519_c2.main) := by
  rintro ⟨n,V,T,c,hn,ht,hd,hb,Γ,C,hl,hm,hs⟩
  have h : Regular T c n := ⟨hn,ht,hd,hb⟩
  have hc : Full Γ C := fun g => (hm g).trans (comm_iff Γ g)
  have l := lattice_data hl
  obtain ⟨J,hJ,hC,hsep,hfix⟩ := obtain_fixator h l hc hs
  exact twist_obstruction h hJ hC hs hsep hfix
