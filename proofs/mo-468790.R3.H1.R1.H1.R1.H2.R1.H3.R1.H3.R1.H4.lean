import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Shared.AGL.Tile
section
section
noncomputable section
namespace OAT
open Function
section Orbit
variable {G X:Type*} [Group G] [MulAction G X]
public def freeOrbitEquiv (h:∀ x:X,Injective fun g:G => g • x) :
    X ≃ (MulAction.orbitRel.Quotient G X) × G :=
  (Equiv.ofBijective (fun p:(MulAction.orbitRel.Quotient G X) × G => p.2 • p.1.out) (by
    let q:= Quotient.mk (MulAction.orbitRel G X)
    have hq (ω:(MulAction.orbitRel.Quotient G X)) (g:G):q (g • ω.out) = ω :=
      (Quotient.sound (s:= MulAction.orbitRel G X) ⟨g,rfl⟩).trans ω.out_eq
    constructor
    · rintro ⟨ω,g⟩ ⟨ω',g'⟩ he
      change g • ω.out = g' • ω'.out at he
      have:ω = ω':= by simpa only [hq] using congrArg q he
      subst ω'
      exact Prod.ext rfl (h ω.out he)
    · intro x
      obtain ⟨g,hg⟩:= Quotient.exact (q x).out_eq.symm
      exact ⟨(q x,g),hg⟩)).symm
variable (h:∀ x:X,Injective fun g:G => g • x)
theorem freeOrbitEquiv_symm_apply (p:(MulAction.orbitRel.Quotient G X) × G) :
    (freeOrbitEquiv h).symm p = p.2 • p.1.out:= rfl
theorem freeOrbitEquiv_smul (g:G) (x:X) :
    freeOrbitEquiv h (g • x) = ((freeOrbitEquiv h x).1,g * (freeOrbitEquiv h x).2):= by
  apply (freeOrbitEquiv h).symm.injective
  rw [Equiv.symm_apply_apply,freeOrbitEquiv_symm_apply,mul_smul,← freeOrbitEquiv_symm_apply h]
  rw [Equiv.symm_apply_apply]
end Orbit
namespace AGL
open Matrix
variable {ι α R S:Type*}
section Slot
variable [Preorder α]
public def isSlot (b:ι→ α) (i:ι):Option ι→ Prop
  | some j => b i < b j
  | none => True
public structure Slot (b:ι→ α) where
  i:ι
  j:Option ι
  h:isSlot b i j
theorem _root_.OAT.AGL.Slot.ext_iff.{_su0,_su1} {ι:Type _su0} {α:Type _su1} {inst:Preorder.{_su1} α} {b:ι→ α} {x y:OAT.AGL.Slot.{_su0,_su1} b}:Eq.{_su0 + 1} x y ↔ Eq.{_su0 + 1} (OAT.AGL.Slot.i.{_su0,_su1} x) (OAT.AGL.Slot.i.{_su0,_su1} y) ∧ Eq.{_su0 + 1} (OAT.AGL.Slot.j.{_su0,_su1} x) (OAT.AGL.Slot.j.{_su0,_su1} y):= by cases x; cases y; simp
theorem _root_.OAT.AGL.Slot.ext.{_su0,_su1} {ι:Type _su0} {α:Type _su1} {inst:Preorder.{_su1} α} {b:ι→ α} {x y:OAT.AGL.Slot.{_su0,_su1} b}:Eq.{_su0 + 1} (OAT.AGL.Slot.i.{_su0,_su1} x) (OAT.AGL.Slot.i.{_su0,_su1} y)→ Eq.{_su0 + 1} (OAT.AGL.Slot.j.{_su0,_su1} x) (OAT.AGL.Slot.j.{_su0,_su1} y)→ Eq.{_su0 + 1} x y:= by cases x; cases y; intros; simp_all
variable {b:ι→ α}
theorem Slot.injective:Injective fun r:Slot b => (r.i,r.j) :=
  fun _ _ e => Slot.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
public instance [Finite ι]:Finite (Slot b):= .of_injective _ Slot.injective
public instance [Finite ι]:Fintype (Slot b):= .ofFinite _
theorem Slot.card_le [Fintype ι] (b:ι→ α) :
    Fintype.card (Slot b) ≤ Fintype.card ι * (Fintype.card ι + 1):= by
  simpa using Fintype.card_le_of_injective _ (Slot.injective (b:= b))
end Slot
variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]
public def entry (g:AGL ι R) (i:ι):Option ι→ R
  | some j => g.lin.val i j
  | none => g.offset i
@[simp] theorem entry_some (g:AGL ι R) (i j:ι):g.entry i (some j) = g.lin.val i j:= rfl
@[simp] theorem entry_none (g:AGL ι R) (i:ι):g.entry i none = g.offset i:= rfl
theorem ext_entry {f g:AGL ι R} (h:∀ i j,f.entry i j = g.entry i j):f = g :=
  AGL.ext (Units.ext (Matrix.ext fun i j => h i j)) (funext fun i => h i none)
theorem entry_map (f:R →+* S) (g:AGL ι R) (i:ι) (j:Option ι) :
    (map f g).entry i j = f (g.entry i j):= by cases j <;> rfl
theorem entry_mul (f g:AGL ι R) (i:ι) (j:Option ι) :
    (f * g).entry i j = (∑ k,f.lin.val i k * g.entry k j) +
      (if j = none then f.offset i else 0):= by
  cases j with
  | none => rw [if_pos rfl]; rfl
  | some _ => rw [if_neg (by simp),add_zero]; exact mul_apply ..
theorem entry_mul_sub (f g:AGL ι R) (i:ι) (j:Option ι) :
    (f * g).entry i j - g.entry i j = (∑ k,(f.lin.val - 1) i k * g.entry k j) +
      (if j = none then f.offset i else 0):= by
  simp [sub_mul,Matrix.one_apply,Finset.sum_sub_distrib,entry_mul,add_sub_right_comm]
variable {b:ι→ α}
public def upper (b:ι→ α) (R:Type*) [CommRing R]:Subgroup (AGL ι R) where
  carrier:= {g | g.lin.val.BlockUnitriangular b}
  one_mem':= blockUnitriangular_one
  mul_mem':= BlockUnitriangular.mul
  inv_mem':= fun {g} hg => BlockUnitriangular.left_inverse hg g.lin.inv_mul
theorem mem_upper {g:AGL ι R}:g ∈ upper b R ↔ g.lin.val.BlockUnitriangular b:= Iff.rfl
theorem shift_mem_upper (b:ι→ α) (x:ι→ R):shift x ∈ upper b R:= blockUnitriangular_one
theorem map_mem_upper {g:AGL ι R} (f:R →+* S) (hg:g ∈ upper b R) :
    map f g ∈ upper b S:= (mem_upper.mp hg).map f
public def mapUpper (b:ι→ α) (f:R →+* S):upper b R →* upper b S :=
  ((map f).comp (upper b R).subtype).codRestrict _ fun g => map_mem_upper f g.2
@[simp] theorem coe_mapUpper (f:R →+* S) (g:upper b R) :
    (mapUpper b f g:AGL ι S) = map f g:= rfl
theorem entry_of_not_isSlot {g:AGL ι R} (hg:g ∈ upper b R) {i:ι} {j:Option ι}
    (h:¬ isSlot b i j):g.entry i j = (1:AGL ι R).entry i j:= by
  cases j with
  | some _ => exact mem_upper.mp hg h
  | none => exact (h trivial).elim
theorem bijective_slots :
    Bijective fun g:upper b R => fun s:Slot b => g.val.entry s.i s.j:= by
  classical
  constructor
  · intro f g e
    refine Subtype.ext (ext_entry fun i j => ?_)
    by_cases h:isSlot b i j
    · exact congrFun e ⟨i,j,h⟩
    · rw [entry_of_not_isSlot f.2 h,entry_of_not_isSlot g.2 h]
  · intro v
    let M:= Matrix.of fun i j:ι =>
      if h:b i < b j then v ⟨i,some j,h⟩ else (1:Matrix ι ι R) i j
    have hM:M.BlockUnitriangular b:= fun _ _ h => dif_neg h
    refine ⟨⟨⟨hM.isUnit.unit,fun i => v ⟨i,none,trivial⟩⟩,hM⟩,funext ?_⟩
    rintro ⟨i,_ | j,h⟩
    · rfl
    · exact dif_pos h
public def upperEquiv (b:ι→ α) (R:Type*) [CommRing R] :
    upper b R ≃ (Slot b→ R) :=
  Equiv.ofBijective _ bijective_slots
theorem upperEquiv_symm_entry (v:Slot b→ R) {i:ι} {j:Option ι} (h:isSlot b i j) :
    ((upperEquiv b R).symm v).val.entry i j = v ⟨i,j,h⟩ :=
  congrFun ((upperEquiv b R).apply_symm_apply v) ⟨i,j,h⟩
public structure Tiling (b:ι→ α) (V:ℕ) where
  w:ι→ ℕ
  dvd (i:ι):w i ∣ V
namespace Tiling
variable {V:ℕ} (T:Tiling b V)
omit [Fintype ι] [DecidableEq ι] [Preorder α] in
theorem pos [NeZero V] (i:ι):0 < T.w i :=
  Nat.pos_of_dvd_of_pos (T.dvd i) (NeZero.pos V)
public def Box (m:ι→ ℕ) (g:AGL ι ℤ):Prop :=
  ∀ ⦃i:ι⦄ ⦃j:Option ι⦄,isSlot b i j →
    m i ≤ g.entry i j ∧ g.entry i j + m i < T.w i
theorem box_zero {g:AGL ι ℤ}:T.Box 0 g ↔
    ∀ ⦃i:ι⦄ ⦃j:Option ι⦄,isSlot b i j→ 0 ≤ g.entry i j ∧ g.entry i j < T.w i:= by
  simp [Box]
theorem box_mono {g:AGL ι ℤ} {m m':ι→ ℕ} (h:m ≤ m') (hg:T.Box m' g) :
    T.Box m g:= by
  intro i j hij
  have:= hg hij
  have hm:m i ≤ m' i:= h i
  omega
public abbrev Fine:= (s:Slot b)→ Fin (T.w s.i)
public abbrev Coarse:= (s:Slot b)→ Fin (V / T.w s.i)
public def fine (x:T.Fine):upper b ℤ :=
  (upperEquiv b ℤ).symm fun s => (x s).val
theorem fine_entry (x:T.Fine) {i:ι} {j:Option ι} (h:isSlot b i j) :
    (T.fine x).val.entry i j = (x ⟨i,j,h⟩).val :=
  upperEquiv_symm_entry _ h
theorem fine_box (x:T.Fine):T.Box 0 (T.fine x):= by
  rw [T.box_zero]
  intro i j h
  rw [T.fine_entry _ h]
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (x ⟨i,j,h⟩).isLt⟩
theorem exists_fine (g:upper b ℤ) (hg:T.Box 0 g):∃ x,T.fine x = g:= by
  rw [T.box_zero] at hg
  let x:T.Fine:= fun s => ⟨(g.val.entry s.i s.j).toNat,by have:= hg s.h; omega⟩
  refine ⟨x,bijective_slots.1 (funext fun s => ?_)⟩
  exact (T.fine_entry x s.h).trans (Int.toNat_of_nonneg (hg s.h).1)
public def coarse (y:T.Coarse):upper b (ZMod V) :=
  (upperEquiv b _).symm fun s => (y s).val * (T.w s.i:ZMod V)
theorem coarse_entry (y:T.Coarse) {i:ι} {j:Option ι} (h:isSlot b i j) :
    (T.coarse y).val.entry i j = (y ⟨i,j,h⟩).val * (T.w i:ZMod V) :=
  upperEquiv_symm_entry _ h
public def combine (p:T.Fine × T.Coarse):upper b (ZMod V) :=
  mapUpper b (Int.castRingHom _) (T.fine p.1) * (T.coarse p.2)⁻¹
theorem combine_mul_coarse (p:T.Fine × T.Coarse) :
    (T.combine p).val * (T.coarse p.2).val =
      map (Int.castRingHom _) (T.fine p.1):= by
  simp [combine]
theorem digits_unique {w:ℕ} (hw:w ∣ V) {x x':Fin w} {y y':Fin (V/w)}
    (h:(x.val:ZMod V) - y.val * w = x'.val - y'.val * w) :
    x = x' ∧ y = y':= by
  have hx:(x.val:ZMod w) = x'.val:= by
    simpa only [map_sub,map_mul,map_natCast,ZMod.natCast_self,mul_zero,sub_zero] using
      congrArg (ZMod.castHom hw (ZMod w)) h
  have he:x = x':= Fin.ext (by
    simpa only [ZMod.val_natCast_of_lt x.isLt,ZMod.val_natCast_of_lt x'.isLt] using
      congrArg ZMod.val hx)
  subst x'
  rw [sub_right_inj,← Nat.cast_mul,← Nat.cast_mul] at h
  have hw0:= x.pos
  have hy (y:Fin (V/w)):y.val * w < V :=
    ((Nat.mul_lt_mul_right hw0).mpr y.isLt).trans_eq (Nat.div_mul_cancel hw)
  have e:= congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hy _),ZMod.val_natCast_of_lt (hy _)] at e
  exact ⟨rfl,Fin.ext (Nat.eq_of_mul_eq_mul_right hw0 e)⟩
theorem combine_inj_slot (p p':T.Fine × T.Coarse)
    (hl:(T.combine p).val.lin = (T.combine p').val.lin)
    (j:Option ι)
    (ho:j = none→ (T.combine p).val.offset = (T.combine p').val.offset)
    {i:ι} (hs:isSlot b i j) :
    p.1 ⟨i,j,hs⟩ = p'.1 ⟨i,j,hs⟩ ∧ p.2 ⟨i,j,hs⟩ = p'.2 ⟨i,j,hs⟩:= by
  have wf:WellFounded fun i j => b j < b i:= by
    let:= Preorder.lift b
    exact wellFounded_gt (α:= ι)
  induction i using wf.induction with
  | h i ih =>
    have he:((T.combine p).val * (T.coarse p.2).val).entry i j - (T.coarse p.2).val.entry i j =
        ((T.combine p').val * (T.coarse p'.2).val).entry i j - (T.coarse p'.2).val.entry i j:= by
      rw [entry_mul_sub,entry_mul_sub,hl]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
      · by_cases hk:b i < b k
        · by_cases hkj:isSlot b k j
          · rw [coarse_entry _ _ hkj,coarse_entry _ _ hkj,(ih k hk hkj).2]
          · rw [entry_of_not_isSlot (T.coarse p.2).2 hkj,
              entry_of_not_isSlot (T.coarse p'.2).2 hkj]
        · rw [(mem_upper.mp (T.combine p').2).sub_one hk,zero_mul,zero_mul]
      · split_ifs with hj
        · rw [ho hj]
        · rfl
    apply digits_unique (T.dvd i)
    simpa only [combine_mul_coarse,entry_map,fine_entry _ _ hs,
      coarse_entry _ _ hs,map_natCast] using he
variable [NeZero V]
theorem bijective_combine:Bijective T.combine:= by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro p p' e
    have h (s:Slot b):p.1 s = p'.1 s ∧ p.2 s = p'.2 s :=
      T.combine_inj_slot p p' (by rw [e]) s.j (fun _ => by rw [e]) s.h
    exact Prod.ext (funext fun s => (h s).1) (funext fun s => (h s).2)
  · rw [Fintype.card_congr (upperEquiv b (ZMod V)),Fintype.card_prod]
    simp only [Fine,Coarse,Fintype.card_pi,Fintype.card_fin,← Finset.prod_mul_distrib,ZMod.card]
    exact Finset.prod_congr rfl fun s _ => Nat.mul_div_cancel' (T.dvd _)
public def pairEquiv:upper b (ZMod V) ≃ T.Fine × T.Coarse :=
  (Equiv.ofBijective _ T.bijective_combine).symm
public def parts:AGL ι (ZMod V) ≃ (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse :=
  (freeOrbitEquiv fun _ _ _ h => Subtype.ext (mul_right_cancel h)).trans
    (Equiv.prodCongr (Equiv.refl _) T.pairEquiv)
theorem parts_symm (t:(MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse) :
    T.parts.symm t = (T.combine t.2).val * t.1.out:= rfl
theorem combine_parts_mul {u:AGL ι (ZMod V)} (hu:u ∈ upper b (ZMod V))
    (a:AGL ι (ZMod V)) :
    (T.combine (T.parts (u*a)).2).val = u * (T.combine (T.parts a).2).val:= by
  let g:upper b (ZMod V):= ⟨u,hu⟩
  change (T.pairEquiv.symm (T.parts (g • a)).2).val = u * (T.pairEquiv.symm (T.parts a).2).val
  simp only [parts,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_snd,
    Equiv.symm_apply_apply]
  exact congrArg (fun p => p.2.val) (freeOrbitEquiv_smul _ g a)
public def tile (a:AGL ι (ZMod V)):AGL ι ℤ :=
  T.fine (T.parts a).2.1
theorem tile_mem_upper (a:AGL ι (ZMod V)):T.tile a ∈ upper b ℤ :=
  (T.fine _).2
theorem tile_box (a:AGL ι (ZMod V)):T.Box 0 (T.tile a) :=
  T.fine_box _
theorem tile_entry (a:AGL ι (ZMod V)) {i:ι} {j:Option ι} (h:isSlot b i j) :
    (T.tile a).entry i j = ((T.parts a).2.1 ⟨i,j,h⟩).val:= T.fine_entry _ h
theorem lin_tile_eq {a a':AGL ι (ZMod V)} (h:a.lin = a'.lin) :
    (T.tile a).lin = (T.tile a').lin:= by
  have hl:(T.combine (T.parts a).2).val.lin = (T.combine (T.parts a').2).val.lin:= by
    have he:a = shift (a.offset - a'.offset) * a':= AGL.ext (by simp [h]) (by simp)
    rw [he,T.combine_parts_mul (shift_mem_upper ..)]
    simp
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (T.tile a).entry i (some j) = (T.tile a').entry i (some j)
  by_cases hij:isSlot b i (some j)
  · rw [tile_entry _ _ hij,tile_entry _ _ hij,(T.combine_inj_slot _ _ hl _ (by simp) hij).1]
  · rw [entry_of_not_isSlot (T.tile_mem_upper a) hij,
      entry_of_not_isSlot (T.tile_mem_upper a') hij]
theorem tile_mul {a:AGL ι (ZMod V)} {g:AGL ι ℤ}
    (hg:g ∈ upper b ℤ) (hm:T.Box 0 (g * T.tile a)) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a:= by
  let p:= (T.parts a).2
  let g':upper b ℤ:= ⟨g,hg⟩
  obtain ⟨x,hx⟩:= T.exists_fine (g' * T.fine p.1) hm
  have he:(T.parts (map (Int.castRingHom _) g * a)).2 = (x,p.2):= by
    apply T.bijective_combine.1
    apply Subtype.ext
    rw [T.combine_parts_mul (map_mem_upper _ hg)]
    simp only [combine,hx,map_mul,Subgroup.coe_mul,mul_assoc]
    rfl
  simp only [tile,he,hx]
  rfl
theorem entry_natAbs_tile (a:AGL ι (ZMod V)) (i:ι) (j:Option ι) :
    ((T.tile a).entry i j).natAbs ≤ T.w i:= by
  by_cases h:isSlot b i j
  · have:= T.box_zero.mp (T.tile_box a) h
    omega
  rw [entry_of_not_isSlot (T.tile_mem_upper a) h]
  apply le_trans (b:= 1) _ (T.pos i)
  cases j <;> simp [Matrix.one_apply]
  split <;> simp
public def cost (g:AGL ι ℤ) (i:ι):ℕ :=
  (∑ k,((g.lin.val - 1) i k).natAbs * T.w k) + (g.offset i).natAbs
theorem entry_sub_natAbs_le (a:AGL ι (ZMod V)) (g:AGL ι ℤ) (i:ι) (j:Option ι) :
    ((g * T.tile a).entry i j - (T.tile a).entry i j).natAbs ≤ T.cost g i:= by
  rw [entry_mul_sub]
  refine (Int.natAbs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (T.entry_natAbs_tile ..)
  · split <;> simp
public def Interior (m:ι→ ℕ) (t:ℕ) (a:AGL ι (ZMod V)):Prop :=
  T.Box (fun i => t * m i) (T.tile a)
theorem interior_mono {m:ι→ ℕ} {t t':ℕ} (ht:t ≤ t') {a:AGL ι (ZMod V)}
    (ha:T.Interior m t' a):T.Interior m t a :=
  T.box_mono (fun _ => Nat.mul_le_mul_right _ ht) ha
theorem interior_zero (m:ι→ ℕ) (a:AGL ι (ZMod V)):T.Interior m 0 a:= by
  simpa only [Interior,zero_mul] using! T.tile_box a
theorem step {g:AGL ι ℤ} {m:ι→ ℕ} (hg:g ∈ upper b ℤ) (hm:T.cost g ≤ m)
    {t:ℕ} {a:AGL ι (ZMod V)} (ha:T.Interior m (t+1) a) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a ∧
      T.Interior m t (map (Int.castRingHom _) g * a):= by
  have h:T.Box (fun i => t * m i) (g * T.tile a):= by
    intro i j hij
    have hbound:= (T.entry_sub_natAbs_le a g i j).trans (hm i)
    have:= ha hij
    simp only [add_mul,one_mul] at this ⊢
    omega
  have he:= T.tile_mul hg (T.box_mono (fun _ => Nat.zero_le _) h)
  exact ⟨he,by simpa only [Interior,he]⟩
end Tiling
end AGL
public def Rare {X:Type*} (A:ℕ) (p:X→ Prop):Prop :=
  A * Nat.card (Subtype p) ≤ Nat.card X
namespace Rare
variable {X Y:Type*} {A B:ℕ} {p q:X→ Prop}
theorem mono [Finite X] (h:Rare A p) (hq:∀ x,q x→ p x):Rare A q :=
  (Nat.mul_le_mul_left _ (Nat.card_mono (s:= q) (t:= p) (Set.toFinite _) (fun _ => hq _))).trans h
theorem weaken (h:Rare A p) (hB:B ≤ A):Rare B p :=
  (Nat.mul_le_mul_right _ hB).trans h
protected theorem equiv (h:Rare A p) (e:Y ≃ X):Rare A (fun y => p (e y)):= by
  let e':{y // p (e y)} ≃ Subtype p:= e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e',Nat.card_congr e]
  exact h
theorem fst (h:Rare A p) (Y:Type*):Rare A (fun z:X × Y => p z.1):= by
  let e:{z:X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1,z.2⟩,z.1.2),fun z => ⟨(z.1.1,z.2),z.1.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Rare,Nat.card_congr e,Nat.card_prod,Nat.card_prod,← mul_assoc]
  exact Nat.mul_le_mul_right _ h
theorem snd (h:Rare A p) (Y:Type*):Rare A (fun z:Y × X => p z.2) :=
  (h.fst Y).equiv (Equiv.prodComm ..)
theorem eval {Z:Y→ Type*} {y:Y} {r:Z y→ Prop} (h:Rare A r) :
    Rare A (fun f:(y':Y)→ Z y' => r (f y)):= by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)
protected theorem «exists» [Finite X] [Fintype Y] {r:Y→ X→ Prop}
    (h:∀ y,Rare (A * Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y,r y x):= by
  let f:(Σ y,Subtype (r y))→ {x // ∃ y,r y x}:= fun z => ⟨z.2.1,z.1,z.2.2⟩
  have hf:Surjective f:= by rintro ⟨x,y,hy⟩; exact ⟨⟨y,x,hy⟩,rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α:= Y)),← mul_assoc,mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)
protected theorem or [Finite X] (hp:Rare (A * 2) p) (hq:Rare (A * 2) q) :
    Rare A (fun x => p x ∨ q x):= by
  simpa using Rare.exists (A:= A) (r:= fun b:Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)
theorem fin_lt {n t:ℕ} (h:A * t ≤ n):Rare A (fun x:Fin n => x.val < t):= by
  let f:{x:Fin n // x.val < t}→ Fin t:= fun x => ⟨x.1.1,x.2⟩
  have hf:Injective f:= fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa
theorem fin_boundary {n t:ℕ} (h:A * 2 * t ≤ n) :
    Rare A (fun x:Fin n => x.val < t ∨ n ≤ x.val + t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val + t at hx
    change n - (x.val + 1) < t
    omega)
end Rare
namespace AGL.Tiling
variable {ι α:Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
  {b:ι→ α} {V:ℕ} [NeZero V] (T:Tiling b V)
theorem rare_not_interior {m:ι→ ℕ} {t A:ℕ}
    (hm:∀ i,A * Fintype.card (Slot b) * 2 * (t * m i) ≤ T.w i) :
    Rare A (fun a => ¬ T.Interior m t a):= by
  have h:Rare A (fun f:T.Fine => ∃ s:Slot b,
      (f s).val < t * m s.i ∨ T.w s.i ≤ (f s).val + t * m s.i) :=
    Rare.exists fun s => Rare.eval (Z:= fun s:Slot b => Fin (T.w s.i))
      (y:= s) (Rare.fin_boundary (hm s.i))
  refine (((h.fst _).snd _).equiv T.parts).mono fun a ha => ?_
  unfold Interior Box at ha
  push Not at ha
  obtain ⟨i,j,hij,hbad⟩:= ha
  refine ⟨⟨i,j,hij⟩,?_⟩
  rw [T.tile_entry _ hij] at hbad
  dsimp at *
  omega
open Matrix
public structure Adequate (U H:ℕ) (m:ι→ ℕ):Prop where
  rare:Rare H (fun a => ¬ T.Interior m H a)
  cost_le:∀ g:AGL ι ℤ,g ∈ upper b ℤ →
    (∀ i j,(g.lin.val i j).natAbs ≤ H)→ (∀ i,(g.offset i).natAbs ≤ U * H)→ T.cost g ≤ m
public def stride (d C:ℕ):ℕ :=
  C + C + C + d * (d+1) * 2 * (d+1)
public def exponent (d C:ℕ):ℕ :=
  stride d C * d
theorem exists_adequate (b:ι→ α) (C U:ℕ) {A:ℕ} (hA:2 ≤ A)
    (hV:U * A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T:Tiling b V,∃ m,T.Adequate U (A ^ C) m ∧
      (∀ i,T.w i ≤ U * A ^ exponent (Fintype.card ι) C) ∧
      (∀ i,(∀ j,¬ b j < b i)→ T.w i = U * A ^ exponent (Fintype.card ι) C):= by
  let d:= Fintype.card ι
  let H:= A ^ C
  let B:= A ^ stride d C
  have hB:0 < B:= Nat.pow_pos (by omega)
  have he:A ^ exponent (Fintype.card ι) C = B ^ d:= pow_mul ..
  rw [he] at hV ⊢
  let k i:= d - blockDepth b i
  have hk i:k i ≤ d:= Nat.sub_le ..
  let T:Tiling b V:= {
    w:= fun i => U * B ^ k i
    dvd:= fun i => (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (hk i))).trans hV }
  let v i:= U * B ^ (k i - 1)
  have hw i:T.w i = v i * B:= by
    have hk1:1 ≤ k i:= Nat.succ_le_of_lt (Nat.sub_pos_of_lt (blockDepth_lt_card b i))
    simp only [T,v,mul_assoc,← pow_succ,Nat.sub_add_cancel hk1]
  let m i:= (d+1) * (H * v i)
  refine ⟨T,m,⟨?_,?_⟩,fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hk i)),?_⟩
  · apply T.rare_not_interior
    intro i
    rw [hw]
    calc
      _ = v i * (H * H * H * (Fintype.card (Slot b) * 2 * (d+1))):= by
        unfold m H
        ac_rfl
      _ ≤ v i * B:= by
        simp only [B,stride,pow_add]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Slot.card_le b))).trans
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
  · intro g hg hl ho i
    change T.cost g i ≤ (d+1) * (H * v i)
    rw [add_mul,one_mul]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_card_nsmul _ _ (H * v i) fun j _ => ?_
      by_cases hij:b i < b j
      · rw [Matrix.sub_apply,one_apply_ne (ne_of_apply_ne _ hij.ne),sub_zero]
        have hkij:k j ≤ k i - 1:= by
          have:= blockDepth_lt hij
          unfold k
          omega
        exact Nat.mul_le_mul (hl i j) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hkij))
      · rw [(mem_upper.mp hg).sub_one hij]
        simp
    · rw [mul_comm H]
      have hvi:U ≤ v i:= Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
      exact (ho i).trans (Nat.mul_le_mul_right _ hvi)
  · intro i hi
    have he':blockDepth b i = 0:= by simp [blockDepth,hi]
    simp [T,k,he']
theorem shift_tile (z:ι→ ZMod V) (hw:∀ i,z i ≠ 0→ T.w i = V)
    (a:AGL ι (ZMod V)) :
    ∃ y:ι→ ℤ,(∀ i,z i = 0→ y i = 0) ∧ (∀ i,(y i).natAbs ≤ V) ∧
      T.tile (shift z * a) = shift y * T.tile a:= by
  let o:= (T.tile a).offset
  let y i:= if z i = 0 then 0 else ((z i + (o i:ZMod V)).val:ℤ) - o i
  have hm:map (Int.castRingHom _) (shift y) = shift z:= by
    rw [map_shift]; congr 1; funext i
    by_cases h:z i = 0 <;> simp [y,h]
  have ho (i:ι):0 ≤ o i ∧ o i < T.w i :=
    T.box_zero.mp (T.tile_box a) (j:= none) trivial
  have hy (i:ι):0 ≤ o i + y i ∧ o i + y i < T.w i:= by
    by_cases h:z i = 0
    · simpa [y,h] using ho i
    have:= (z i + (o i:ZMod V)).val_lt
    simp only [y,if_neg h,hw i h]
    omega
  refine ⟨y,fun _ h => if_pos h,fun i => ?_,?_⟩
  · have:= Nat.le_of_dvd (NeZero.pos V) (T.dvd i)
    have:= ho i; have:= hy i; omega
  · rw [← hm]
    apply T.tile_mul (shift_mem_upper ..)
    rw [T.box_zero]
    rintro i (_ | j) hij
    · simpa using hy i
    · simpa using T.box_zero.mp (T.tile_box a) hij
end AGL.Tiling
open Matrix
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {W:ℕ}
theorem int_natAbs_det_bound (M:Matrix ι ι ℤ) (h:∀ i j,(M i j).natAbs ≤ W) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι:= by
  rw [det_apply',← Fintype.card_perm]
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  rw [Int.natAbs_mul,Int.cast_id,Int.units_natAbs,one_mul]
  let f:ℤ →* ℕ:= ⟨⟨Int.natAbs,rfl⟩,Int.natAbs_mul⟩
  change f _ ≤ _
  rw [map_prod]
  exact Finset.prod_le_pow_card _ _ _ fun _ _ => h _ _
theorem int_natAbs_inv_mulVec_bound (g:GL ι ℤ) (hg:∀ i j,(g.val i j).natAbs ≤ W)
    (b:ι→ ℤ) (hb:∀ i,(b i).natAbs ≤ W) (i:ι) :
    ((g⁻¹.val *ᵥ b) i).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι:= by
  have he:g.val.adjugate = g.val.det • g⁻¹.val:= by
    simpa [Matrix.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
  have hd:g.val.det.natAbs = 1:= Int.units_natAbs (GeneralLinearGroup.det g)
  have h:∀ j k,((g.val.updateCol i b) j k).natAbs ≤ W:= by
    intro j k; rw [updateCol_apply]; split
    · exact hb _
    · exact hg _ _
  have:= int_natAbs_det_bound _ h
  rw [← cramer_apply,cramer_eq_adjugate_mulVec,he,smul_mulVec,Pi.smul_apply,smul_eq_mul,
    Int.natAbs_mul,hd,one_mul] at this
  exact this
theorem AGL.coord_natAbs_le (hW:1 ≤ W) (g:AGL ι ℤ)
    (hg:∀ i j,(g.entry i j).natAbs ≤ W) (r:Coord ι) :
    (g.coord r).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι:= by
  have hd:0 < Fintype.card ι:= by
    cases r <;> exact Fintype.card_pos_iff.mpr ⟨by assumption⟩
  have h:W ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι :=
    (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  cases r with
  | lin i j => exact (hg i (some j)).trans h
  | offset i => exact (hg i none).trans h
  | linInv i j =>
    simpa [mulVec_single_one] using int_natAbs_inv_mulVec_bound g.lin
      (fun i j => hg i (some j)) (Pi.single j 1) (by
        intro k; by_cases h:k = j <;> simp [h,hW]) i
  | offsetInv i =>
    rw [coord,offset_inv,Pi.neg_apply,Int.natAbs_neg]
    exact int_natAbs_inv_mulVec_bound _ (fun i j => hg i (some j)) _ (fun i => hg i none) i
namespace AGL.Tiling
public def coordExponent (d C:ℕ):ℕ :=
  d.factorial + exponent d C * d
theorem turnkey {α:Type*} [Preorder α] (b:ι→ α) (C:ℕ) {A V:ℕ} [NeZero V]
    (hA:2 ≤ A) (hV:A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T:Tiling b V,∃ m,T.Adequate 1 (A ^ C) m ∧
      ∀ a r,((T.tile a).coord r).natAbs ≤ A ^ coordExponent (Fintype.card ι) C:= by
  obtain ⟨T,m,hm,hw,_⟩:= exists_adequate b C 1 (V:= V) hA (by simpa)
  simp only [one_mul] at hw
  refine ⟨T,m,hm,fun a r =>
    (coord_natAbs_le ?_ (T.tile a) (fun i j => (T.entry_natAbs_tile a i j).trans (hw i)) r).trans ?_⟩
  · exact Nat.one_le_pow _ _ (by omega)
  · rw [coordExponent,pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
end AGL.Tiling
end OAT
end
end
end

-- Shared.MatrixBlocks
section
section
noncomputable section
namespace OAT
open Matrix
variable {i j m n p q R S:Type*}
section
variable (A:Matrix (i ⊕ j) (m ⊕ n) R)
theorem toBlocks₁₁_zero [Zero R] :
    toBlocks₁₁ (0:Matrix (i ⊕ j) (m ⊕ n) R) = 0:= rfl
theorem toBlocks₁₁_one [DecidableEq m] [DecidableEq n] [Zero R] [One R] :
    toBlocks₁₁ (1:Matrix (m ⊕ n) (m ⊕ n) R) = 1 :=
  congrArg toBlocks₁₁ fromBlocks_one.symm
theorem toBlocks₁₁_map (f:R→ S) :
    toBlocks₁₁ (A.map f) = A.toBlocks₁₁.map f:= rfl
theorem toBlocks₁₁_transpose :
    toBlocks₁₁ Aᵀ = A.toBlocks₁₁ᵀ:= rfl
theorem toBlocks₁₂_zero [Zero R] :
    toBlocks₁₂ (0:Matrix (i ⊕ j) (m ⊕ n) R) = 0:= rfl
theorem toBlocks₁₂_one [DecidableEq m] [DecidableEq n] [Zero R] [One R] :
    toBlocks₁₂ (1:Matrix (m ⊕ n) (m ⊕ n) R) = 0 :=
  congrArg toBlocks₁₂ fromBlocks_one.symm
theorem toBlocks₁₂_map (f:R→ S) :
    toBlocks₁₂ (A.map f) = A.toBlocks₁₂.map f:= rfl
theorem toBlocks₁₂_transpose :
    toBlocks₁₂ Aᵀ = A.toBlocks₂₁ᵀ:= rfl
theorem toBlocks₂₁_zero [Zero R] :
    toBlocks₂₁ (0:Matrix (i ⊕ j) (m ⊕ n) R) = 0:= rfl
theorem toBlocks₂₁_one [DecidableEq m] [DecidableEq n] [Zero R] [One R] :
    toBlocks₂₁ (1:Matrix (m ⊕ n) (m ⊕ n) R) = 0 :=
  congrArg toBlocks₂₁ fromBlocks_one.symm
theorem toBlocks₂₁_map (f:R→ S) :
    toBlocks₂₁ (A.map f) = A.toBlocks₂₁.map f:= rfl
theorem toBlocks₂₁_transpose :
    toBlocks₂₁ Aᵀ = A.toBlocks₁₂ᵀ:= rfl
theorem toBlocks₂₂_zero [Zero R] :
    toBlocks₂₂ (0:Matrix (i ⊕ j) (m ⊕ n) R) = 0:= rfl
theorem toBlocks₂₂_one [DecidableEq m] [DecidableEq n] [Zero R] [One R] :
    toBlocks₂₂ (1:Matrix (m ⊕ n) (m ⊕ n) R) = 1 :=
  congrArg toBlocks₂₂ fromBlocks_one.symm
theorem toBlocks₂₂_map (f:R→ S) :
    toBlocks₂₂ (A.map f) = A.toBlocks₂₂.map f:= rfl
theorem toBlocks₂₂_transpose :
    toBlocks₂₂ Aᵀ = A.toBlocks₂₂ᵀ:= rfl
variable [NonUnitalNonAssocSemiring R] [Fintype m] [Fintype n]
variable (B:Matrix (m ⊕ n) (p ⊕ q) R)
theorem toBlocks₁₁_mul :
    (A * B).toBlocks₁₁ =
      A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁:= by
  rw [← fromBlocks_toBlocks A,← fromBlocks_toBlocks B,fromBlocks_multiply]; rfl
theorem toBlocks₁₂_mul :
    (A * B).toBlocks₁₂ =
      A.toBlocks₁₁ * B.toBlocks₁₂ + A.toBlocks₁₂ * B.toBlocks₂₂:= by
  rw [← fromBlocks_toBlocks A,← fromBlocks_toBlocks B,fromBlocks_multiply]; rfl
theorem toBlocks₂₁_mul :
    (A * B).toBlocks₂₁ =
      A.toBlocks₂₁ * B.toBlocks₁₁ + A.toBlocks₂₂ * B.toBlocks₂₁:= by
  rw [← fromBlocks_toBlocks A,← fromBlocks_toBlocks B,fromBlocks_multiply]; rfl
theorem toBlocks₂₂_mul :
    (A * B).toBlocks₂₂ =
      A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂:= by
  rw [← fromBlocks_toBlocks A,← fromBlocks_toBlocks B,fromBlocks_multiply]; rfl
end
section Tri
variable [NonUnitalNonAssocSemiring R] [Fintype m] [Fintype n]
  {A:Matrix (i ⊕ j) (m ⊕ n) R} {B:Matrix (m ⊕ n) (p ⊕ q) R}
theorem toBlocks₂₁_mul_zero (hA:A.toBlocks₂₁ = 0) (hB:B.toBlocks₂₁ = 0) :
    (A * B).toBlocks₂₁ = 0:= by
  rw [toBlocks₂₁_mul,hA,hB,Matrix.zero_mul,Matrix.mul_zero,add_zero]
theorem toBlocks₂₂_mul_upper (h:A.toBlocks₂₁ = 0) :
    (A * B).toBlocks₂₂ = A.toBlocks₂₂ * B.toBlocks₂₂:= by
  rw [toBlocks₂₂_mul,h,Matrix.zero_mul,zero_add]
theorem toBlocks₁₁_mul_upper (h:B.toBlocks₂₁ = 0) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁:= by
  rw [toBlocks₁₁_mul,h,Matrix.mul_zero,add_zero]
theorem toBlocks₁₂_mul_zero (hA:A.toBlocks₁₂ = 0) (hB:B.toBlocks₁₂ = 0) :
    (A * B).toBlocks₁₂ = 0:= by
  rw [toBlocks₁₂_mul,hA,hB,Matrix.zero_mul,Matrix.mul_zero,add_zero]
theorem toBlocks₁₁_mul_lower (h:A.toBlocks₁₂ = 0) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁:= by
  rw [toBlocks₁₁_mul,h,Matrix.zero_mul,add_zero]
theorem toBlocks₂₂_mul_lower (h:B.toBlocks₁₂ = 0) :
    (A * B).toBlocks₂₂ = A.toBlocks₂₂ * B.toBlocks₂₂:= by
  rw [toBlocks₂₂_mul,h,Matrix.mul_zero,zero_add]
theorem mulVec_comp_inl (x:m ⊕ n→ R) :
    (A *ᵥ x) ∘ Sum.inl =
      A.toBlocks₁₁ *ᵥ (x ∘ Sum.inl) + A.toBlocks₁₂ *ᵥ (x ∘ Sum.inr):= by
  rw [← fromBlocks_toBlocks A,fromBlocks_mulVec]; rfl
theorem mulVec_comp_inl_of_zero (h:A.toBlocks₁₂ = 0) (x:m ⊕ n→ R) :
    (A *ᵥ x) ∘ Sum.inl = A.toBlocks₁₁ *ᵥ (x ∘ Sum.inl):= by
  rw [mulVec_comp_inl,h,zero_mulVec,add_zero]
theorem mulVec_elim_left_of_zero (h:A.toBlocks₂₁ = 0) (x:m→ R) :
    A *ᵥ Sum.elim x 0 = Sum.elim (A.toBlocks₁₁ *ᵥ x) 0:= by
  rw [← fromBlocks_toBlocks A,fromBlocks_mulVec,h,
      show Sum.elim x (0:n→ R) ∘ Sum.inr = 0 from rfl,
      mulVec_zero,mulVec_zero,zero_mulVec,add_zero,add_zero]
  rfl
theorem mulVec_comp_inr (x:m ⊕ n→ R) :
    (A *ᵥ x) ∘ Sum.inr =
      A.toBlocks₂₁ *ᵥ (x ∘ Sum.inl) + A.toBlocks₂₂ *ᵥ (x ∘ Sum.inr):= by
  rw [← fromBlocks_toBlocks A,fromBlocks_mulVec]; rfl
theorem mulVec_comp_inr_of_zero (h:A.toBlocks₂₁ = 0) (x:m ⊕ n→ R) :
    (A *ᵥ x) ∘ Sum.inr = A.toBlocks₂₂ *ᵥ (x ∘ Sum.inr):= by
  rw [mulVec_comp_inr,h,zero_mulVec,zero_add]
theorem mulVec_elim_right_of_zero (h:A.toBlocks₁₂ = 0) (x:n→ R) :
    A *ᵥ Sum.elim (0:m→ R) x = Sum.elim (0:i→ R) (A.toBlocks₂₂ *ᵥ x):= by
  rw [← fromBlocks_toBlocks A,fromBlocks_mulVec,h,
      show Sum.elim (0:m→ R) x ∘ Sum.inl = 0 from rfl,
      mulVec_zero,mulVec_zero,zero_mulVec,add_zero,zero_add]
  rfl
end Tri
variable [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable (A:GL (m ⊕ n) R)
public def upperGL₁₁ (h:A.val.toBlocks₂₁ = 0):GL m R :=
  .mkOfMulEqOne A.val.toBlocks₁₁ A⁻¹.val.toBlocks₁₁ (by
    apply mul_eq_one_comm.mpr
    rw [← toBlocks₁₁_mul_upper h,Units.inv_mul,toBlocks₁₁_one])
@[simp] theorem upperGL₁₁_val (h:A.val.toBlocks₂₁ = 0) :
    (upperGL₁₁ A h).val = A.val.toBlocks₁₁:= rfl
@[simp] theorem upperGL₁₁_inv_val (h:A.val.toBlocks₂₁ = 0) :
    (upperGL₁₁ A h)⁻¹.val = A⁻¹.val.toBlocks₁₁:= rfl
public def upperGL₂₂ (h:A.val.toBlocks₂₁ = 0):GL n R :=
  .mkOfMulEqOne A.val.toBlocks₂₂ A⁻¹.val.toBlocks₂₂ (by
    rw [← toBlocks₂₂_mul_upper h,Units.mul_inv,toBlocks₂₂_one])
@[simp] theorem upperGL₂₂_val (h:A.val.toBlocks₂₁ = 0) :
    (upperGL₂₂ A h).val = A.val.toBlocks₂₂:= rfl
@[simp] theorem upperGL₂₂_inv_val (h:A.val.toBlocks₂₁ = 0) :
    (upperGL₂₂ A h)⁻¹.val = A⁻¹.val.toBlocks₂₂:= rfl
public def lowerGL₁₁ (h:A.val.toBlocks₁₂ = 0):GL m R :=
  .mkOfMulEqOne A.val.toBlocks₁₁ A⁻¹.val.toBlocks₁₁ (by
    rw [← toBlocks₁₁_mul_lower h,Units.mul_inv,toBlocks₁₁_one])
@[simp] theorem lowerGL₁₁_val (h:A.val.toBlocks₁₂ = 0) :
    (lowerGL₁₁ A h).val = A.val.toBlocks₁₁:= rfl
@[simp] theorem lowerGL₁₁_inv_val (h:A.val.toBlocks₁₂ = 0) :
    (lowerGL₁₁ A h)⁻¹.val = A⁻¹.val.toBlocks₁₁:= rfl
public def lowerGL₂₂ (h:A.val.toBlocks₁₂ = 0):GL n R :=
  .mkOfMulEqOne A.val.toBlocks₂₂ A⁻¹.val.toBlocks₂₂ (by
    apply mul_eq_one_comm.mpr
    rw [← toBlocks₂₂_mul_lower h,Units.inv_mul,toBlocks₂₂_one])
@[simp] theorem lowerGL₂₂_val (h:A.val.toBlocks₁₂ = 0) :
    (lowerGL₂₂ A h).val = A.val.toBlocks₂₂:= rfl
@[simp] theorem lowerGL₂₂_inv_val (h:A.val.toBlocks₁₂ = 0) :
    (lowerGL₂₂ A h)⁻¹.val = A⁻¹.val.toBlocks₂₂:= rfl
variable {A}
theorem toBlocks₂₁_units_inv (h:A.val.toBlocks₂₁ = 0):A⁻¹.val.toBlocks₂₁ = 0:= by
  have e:= congrArg toBlocks₂₁ A.mul_inv
  rw [toBlocks₂₁_mul,h,Matrix.zero_mul,zero_add,toBlocks₂₁_one] at e
  change (upperGL₂₂ A h).val * A⁻¹.val.toBlocks₂₁ = 0 at e
  rw [← Matrix.one_mul A⁻¹.val.toBlocks₂₁,
      ← Units.inv_mul (upperGL₂₂ A h),Matrix.mul_assoc,e,Matrix.mul_zero]
theorem toBlocks₂₁_inv {M:Matrix (m ⊕ n) (m ⊕ n) R} (h:M.toBlocks₂₁ = 0) :
    M⁻¹.toBlocks₂₁ = 0:= by
  by_cases u:IsUnit M.det
  · obtain ⟨A,rfl⟩:= (Matrix.isUnit_iff_isUnit_det M).mpr u
    rw [← GeneralLinearGroup.coe_inv]
    exact toBlocks₂₁_units_inv h
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ u,toBlocks₂₁_zero]
theorem toBlocks₁₂_units_inv (h:A.val.toBlocks₁₂ = 0):A⁻¹.val.toBlocks₁₂ = 0:= by
  have e:= congrArg toBlocks₁₂ A.mul_inv
  rw [toBlocks₁₂_mul,h,Matrix.zero_mul,add_zero,toBlocks₁₂_one] at e
  change (lowerGL₁₁ A h).val * A⁻¹.val.toBlocks₁₂ = 0 at e
  rw [← Matrix.one_mul A⁻¹.val.toBlocks₁₂,
      ← Units.inv_mul (lowerGL₁₁ A h),Matrix.mul_assoc,e,Matrix.mul_zero]
theorem toBlocks₁₂_inv {M:Matrix (m ⊕ n) (m ⊕ n) R} (h:M.toBlocks₁₂ = 0) :
    M⁻¹.toBlocks₁₂ = 0:= by
  by_cases u:IsUnit M.det
  · obtain ⟨A,rfl⟩:= (Matrix.isUnit_iff_isUnit_det M).mpr u
    rw [← GeneralLinearGroup.coe_inv]
    exact toBlocks₁₂_units_inv h
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ u,toBlocks₁₂_zero]
end OAT
end
end
end

-- CurvePeriods.Swap.Position
section
section
noncomputable section
namespace OAT.CurvePeriods.Swap
open Matrix hiding ext map
public structure Position (d C R:Type*) [Fintype d] [DecidableEq d] [CommRing R] where
  lin:GL d R
  off:Matrix d C R
namespace Position
variable {d C R S:Type*} [Fintype d] [DecidableEq d] [CommRing R] [CommRing S]
theorem ext {x y:Position d C R} (hl:x.lin = y.lin) (ho:x.off = y.off):x = y:= by cases x; cases y; simp_all
public def equiv:Position d C R ≃ GL d R × Matrix d C R where
  toFun p:= (p.lin,p.off)
  invFun x:= ⟨x.1,x.2⟩
  left_inv _:= rfl
  right_inv _:= rfl
public instance [Finite C] [Finite R]:Finite (Position d C R):= .of_equiv _ equiv.symm
public instance [Finite C] [Finite R]:Fintype (Position d C R):= .ofFinite _
public instance:DecidableEq (Position d C R):= Classical.typeDecidableEq _
public instance:One (Position d C R):= ⟨⟨1,0⟩⟩
public instance:Mul (Position d C R):= ⟨fun p q => ⟨p.lin * q.lin,p.off + p.lin.val * q.off⟩⟩
public instance:Inv (Position d C R):= ⟨fun p => ⟨p.lin⁻¹,-(p.lin⁻¹.val * p.off)⟩⟩
variable (p q:Position d C R)
@[simp] theorem lin_one:(1:Position d C R).lin = 1:= rfl
@[simp] theorem lin_mul:(p * q).lin = p.lin * q.lin:= rfl
@[simp] theorem lin_inv:p⁻¹.lin = p.lin⁻¹:= rfl
@[simp] theorem off_one:(1:Position d C R).off = 0:= rfl
@[simp] theorem off_mul:(p * q).off = p.off + p.lin.val * q.off:= rfl
theorem off_inv:p⁻¹.off = -(p.lin⁻¹.val * p.off):= rfl
public instance:Group (Position d C R) where
  mul_assoc p q r:= Position.ext (by simp [mul_assoc]) (by
    simp [Matrix.mul_assoc,Matrix.mul_add,add_assoc])
  one_mul p:= Position.ext (by simp) (by simp)
  mul_one p:= Position.ext (by simp) (by simp)
  inv_mul_cancel p:= Position.ext (by simp) (by simp [off_inv])
public def map (f:R →+* S):Position d C R →* Position d C S where
  toFun p:= ⟨GeneralLinearGroup.map f p.lin,p.off.map f⟩
  map_one':= Position.ext (by simp) (Matrix.map_zero _ (map_zero _))
  map_mul' p q:= Position.ext (by simp) (by
    change (p.off + p.lin.val * q.off).map f = _
    rw [Matrix.map_add _ (map_add f),Matrix.map_mul]
    rfl)
@[simp] theorem lin_map (f:R →+* S) :
    (map f p).lin = GeneralLinearGroup.map f p.lin:= rfl
@[simp] theorem off_map (f:R →+* S) :
    (map f p).off = p.off.map f:= rfl
public abbrev reduce (V:ℕ):Position d C ℤ →* Position d C (ZMod V):= map (Int.castRingHom _)
public def cell (c:C):Position d C R →* AGL d R where
  toFun p:= ⟨p.lin,p.off.col c⟩
  map_one':= rfl
  map_mul' p q:= AGL.ext rfl (by
    change _ = p.lin.val *ᵥ q.off.col c + p.off.col c
    rw [add_comm]
    rfl)
@[simp] theorem lin_cell (c:C):(cell c p).lin = p.lin:= rfl
@[simp] theorem offset_cell (c:C):(cell c p).offset = p.off.col c:= rfl
theorem cell_map (f:R →+* S) (c:C) :
    cell c (map f p) = AGL.map f (cell c p):= rfl
theorem cell_ext [Nonempty C] {p q:Position d C R} (h:∀ c,cell c p = cell c q) :
    p = q :=
  Position.ext (congrArg AGL.lin (h (Classical.ofNonempty)))
    (Matrix.ext fun i c => congrArg (fun g:AGL d R => g.offset i) (h c))
theorem rare_cell {H:ℕ} {P:AGL d R→ Prop} (h:Rare H P) (c:C) :
    Rare H (fun p => P (cell c p)):= by
  classical
  let cols:Matrix d C R ≃ (C→ d→ R) :=
    ⟨Matrix.col,fun f => Matrix.of fun i c => f c i,fun _ => rfl,fun _ => rfl⟩
  let e:(GL d R × (d→ R)) ≃ AGL d R :=
    ⟨fun x => ⟨x.1,x.2⟩,fun g => (g.lin,g.offset),fun _ => rfl,fun _ => rfl⟩
  exact ((((h.equiv e).fst _).equiv (Equiv.prodAssoc ..).symm).equiv
    (Equiv.prodCongr (.refl _) (cols.trans (Equiv.piSplitAt c (fun _ => d→ R))))).equiv equiv
public def linear (C:Type*):GL d R →* Position d C R where
  toFun g:= ⟨g,0⟩
  map_one':= rfl
  map_mul' g h:= Position.ext rfl (by simp)
@[simp] theorem lin_linear (g:GL d R):(linear C g).lin = g:= rfl
@[simp] theorem off_linear (g:GL d R):(linear C g).off = 0:= rfl
theorem linear_injective:Function.Injective (linear C (d:= d) (R:= R)) :=
  fun _ _ e => congrArg lin e
theorem map_linear (g:GL d R) (f:R →+* S) :
    map f (linear C g) = linear C (GeneralLinearGroup.map f g) :=
  Position.ext rfl (Matrix.map_zero _ (map_zero _))
public def shift (x:Matrix d C R):Position d C R:= ⟨1,x⟩
variable (x y:Matrix d C R)
@[simp] theorem lin_shift:(shift x).lin = 1:= rfl
@[simp] theorem off_shift:(shift x).off = x:= rfl
@[simp] theorem shift_zero:shift (0:Matrix d C R) = 1:= rfl
theorem shift_add:shift (x + y) = shift x * shift y:= Position.ext (by simp) (by simp)
theorem shift_neg:shift (-x) = (shift x)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by simp [← shift_add])).symm
@[simp] theorem off_shift_mul:(shift x * p).off = x + p.off:= by simp
theorem cell_shift (c:C):cell c (shift x) = AGL.shift (x.col c):= rfl
@[simp] theorem map_shift (f:R →+* S):map f (shift x) = shift (x.map f) :=
  Position.ext (by simp) rfl
theorem conj_shift:p * shift x * p⁻¹ = shift (p.lin.val * x):= by
  rw [mul_inv_eq_iff_eq_mul]
  exact Position.ext (by simp) (by simp [add_comm])
theorem decompose:shift p.off * linear C p.lin = p :=
  Position.ext (by simp) (by simp)
variable {b:d→ ℕ} {V:ℕ} [NeZero V] (T:AGL.Tiling b V)
public def tile (a:Position d C (ZMod V)):Position d C ℤ where
  lin:= (T.tile (AGL.linear a.lin)).lin
  off:= Matrix.of fun i c => (T.tile (cell c a)).offset i
@[simp] theorem cell_tile (a:Position d C (ZMod V)) (c:C) :
    cell c (tile T a) = T.tile (cell c a) :=
  AGL.ext (T.lin_tile_eq rfl) rfl
theorem tile_upper (a:Position d C (ZMod V)) :
    (tile T a).lin.val.BlockUnitriangular b :=
  AGL.mem_upper.mp (T.tile_mem_upper _)
public def Interior (m:d→ ℕ) (t:ℕ) (a:Position d C (ZMod V)):Prop :=
  ∀ c,T.Interior m t (cell c a)
variable {T} {m:d→ ℕ} {U H t:ℕ} {a:Position d C (ZMod V)}
theorem Interior.mono (h:Interior T m t a) {t':ℕ} (ht:t' ≤ t):Interior T m t' a :=
  fun c => T.interior_mono ht (h c)
theorem rare_not_interior [Fintype C] (hT:T.Adequate U H m) {A:ℕ}
    (hA:A * Fintype.card C ≤ H) :
    Rare A (fun a:Position d C (ZMod V) => ¬ Interior T m H a) :=
  (Rare.exists fun c => rare_cell (hT.rare.weaken hA) c).mono fun _ h => not_forall.mp h
public structure Small (b:d→ ℕ) (U H:ℕ) (g:Position d C ℤ):Prop where
  upper:g.lin.val.BlockUnitriangular b
  lin:∀ i j,(g.lin.val i j).natAbs ≤ H
  off:∀ i c,(g.off i c).natAbs ≤ U * H
theorem step [Nonempty C] (hT:T.Adequate U H m) {g:Position d C ℤ} (hg:Small b U H g)
    (ha:Interior T m (t + 1) a) :
    tile T (reduce V g * a) = g * tile T a ∧ Interior T m t (reduce V g * a):= by
  have h (c:C):T.tile (cell c (reduce V g * a)) = cell c g * T.tile (cell c a) ∧
      T.Interior m t (cell c (reduce V g * a)):= by
    rw [map_mul,reduce,cell_map]
    have hc:cell c g ∈ AGL.upper b ℤ:= hg.upper
    exact T.step hc (hT.cost_le _ hc hg.lin (fun i => hg.off i c)) (ha c)
  refine ⟨cell_ext fun c => ?_,fun c => (h c).2⟩
  rw [cell_tile,map_mul _ g,cell_tile]
  exact (h c).1
theorem small_shift (hH:1 ≤ H) {x:Matrix d C ℤ} (hx:∀ i c,(x i c).natAbs ≤ U * H) :
    Small b U H (shift x) :=
  ⟨blockUnitriangular_one,by intro i j; simp [Matrix.one_apply]; split <;> simp [hH],hx⟩
theorem shift_tile [Nonempty C] (z:Matrix d C (ZMod V))
    (hw:∀ i c,z i c ≠ 0→ T.w i = V) (a:Position d C (ZMod V)) :
    ∃ y:Matrix d C ℤ,(∀ i c,z i c = 0→ y i c = 0) ∧ (∀ i c,(y i c).natAbs ≤ V) ∧
      tile T (shift z * a) = shift y * tile T a:= by
  choose y hs hb he using fun c => T.shift_tile (z.col c) (fun i => hw i c) (cell c a)
  refine ⟨Matrix.of fun i c => y c i,fun i c => hs c i,fun i c => hb c i,cell_ext fun c => ?_⟩
  simp only [cell_tile,map_mul,cell_shift]
  exact he c
end Position
public abbrev Panel (d C R:Type*) [Fintype d] [DecidableEq d] [CommRing R] :=
  Position (d ⊕ d) C R
namespace Position
open Groups
variable {d C R S:Type*} [Fintype d] [DecidableEq d] [CommRing R] [CommRing S]
public def yStep (C:Type*):GL d R →* Panel d C R :=
  (linear C).comp (glSum.comp (.inr _ _))
public def column (d C:Type*) [Fintype d] [DecidableEq d] (z:R):Panel d C R :=
  linear C
    { val:= fromBlocks 1 (z • 1) 0 1
      inv:= fromBlocks 1 ((-z) • 1) 0 1
      val_inv:= by simp [fromBlocks_multiply]
      inv_val:= by simp [fromBlocks_multiply] }
public def yShift (x:Matrix d C R):Panel d C R :=
  shift (fromRows 0 x)
public def central (x:Matrix d C R):Panel d C R :=
  shift (fromRows x 0)
public def frame (C:Type*):GL d R →* Panel d C R :=
  (linear C).comp (glSum.comp ((MonoidHom.id _).prod (.id _)))
public def transport (g:GL d R):Panel d C R ≃* Panel d C R :=
  MulAut.conj (frame C g)
variable (p:Panel d C R) (g h:GL d R) (z:R) (x y:Matrix d C R) (f:R →+* S)
theorem transport_apply:transport g p = frame C g * p * (frame C g)⁻¹:= rfl
@[simp] theorem lin_frame:(frame C g).lin = glSum (g,g):= rfl
@[simp] theorem off_frame:(frame C g).off = 0:= rfl
@[simp] theorem lin_yStep:(yStep C g).lin = glSum (1,g):= rfl
@[simp] theorem off_yStep:(yStep C g).off = 0:= rfl
theorem yStep_injective:Function.Injective (yStep C (d:= d) (R:= R)) :=
  fun _ _ e => congrArg Prod.snd (glSum_injective (linear_injective e))
@[simp] theorem val_lin_column:(column d C z).lin.val = fromBlocks 1 (z • 1) 0 1:= rfl
@[simp] theorem off_column:(column d C z).off = 0:= rfl
theorem column_neg:column d C (-z) = (column d C z)⁻¹ :=
  Position.ext (Units.ext rfl) (by simp [off_inv])
omit [Fintype d] [DecidableEq d] in
theorem add_fromRows (a b x y:Matrix d C R) :
    fromRows a b + fromRows x y = fromRows (a + x) (b + y) :=
  Matrix.ext (by rintro (_ | _) c <;> rfl)
@[simp] theorem lin_yShift:(yShift x).lin = 1:= rfl
@[simp] theorem off_yShift:(yShift x).off = fromRows 0 x:= rfl
@[simp] theorem yShift_zero:yShift (0:Matrix d C R) = 1:= by simp [yShift]
theorem yShift_add:yShift (x + y) = yShift x * yShift y:= by
  simp [yShift,← shift_add,add_fromRows]
@[simp] theorem lin_central:(central x).lin = 1:= rfl
@[simp] theorem off_central:(central x).off = fromRows x 0:= rfl
theorem shift_both:shift (fromRows x y) = central x * yShift y:= by
  simp [central,yShift,← shift_add,add_fromRows]
theorem yStep_yShift :
    yStep C g * yShift x * (yStep C g)⁻¹ = yShift (g.val * x):= by
  simp [yShift,conj_shift,fromBlocks_mul_fromRows]
theorem column_yShift :
    column d C (1:R) * yShift x * (column d C (1:R))⁻¹ = central x * yShift x:= by
  rw [← shift_both]
  simp [yShift,conj_shift,fromBlocks_mul_fromRows]
theorem shift_fromRows_eq :
    shift (fromRows x y) =
      column d C (1:R) * yShift x * column d C (-1:R) * yShift (y - x):= by
  rw [column_neg,column_yShift,mul_assoc,← yShift_add,add_sub_cancel,shift_both]
@[simp] theorem map_frame :
    map f (frame C g) = frame C (GeneralLinearGroup.map f g) :=
  Position.ext (by simp [map_glSum]) (Matrix.map_zero _ (map_zero _))
@[simp] theorem map_yStep :
    map f (yStep C g) = yStep C (GeneralLinearGroup.map f g) :=
  Position.ext (by simp [map_glSum]) (Matrix.map_zero _ (map_zero _))
@[simp] theorem map_column:map f (column d C z) = column d C (f z) :=
  Position.ext (Units.ext (by
    ext i j; cases i <;> cases j <;> simp [Matrix.one_apply,apply_ite f])) (Matrix.map_zero _ (map_zero _))
@[simp] theorem map_yShift:map f (yShift x) = yShift (x.map f):= by
  simp [yShift,fromRows_map,Matrix.map_zero _ (map_zero _)]
@[simp] theorem map_central:map f (central x) = central (x.map f):= by
  simp [central,fromRows_map,Matrix.map_zero _ (map_zero _)]
@[simp] theorem map_transport :
    map f (transport g p) = transport (GeneralLinearGroup.map f g) (map f p):= by
  simp [transport_apply]
@[simp] theorem transport_one:transport 1 p = p:= by simp [transport_apply]
theorem lin_transport :
    (transport g p).lin = glSum (g,g) * p.lin * (glSum (g,g))⁻¹:= by simp [transport_apply]
@[simp] theorem transport_yStep :
    transport g (yStep C h) = yStep C (g * h * g⁻¹):= by
  rw [transport_apply,mul_inv_eq_iff_eq_mul]
  exact Position.ext (by simp [← map_mul]) (by simp [off_inv])
@[simp] theorem transport_column:transport g (column d C z) = column d C z:= by
  rw [transport_apply,mul_inv_eq_iff_eq_mul]
  exact Position.ext (Units.ext (by simp [fromBlocks_multiply])) (by simp)
@[simp] theorem transport_yShift :
    transport g (yShift x) = yShift (g.val * x):= by
  simp [transport_apply,yShift,conj_shift,fromBlocks_mul_fromRows]
@[simp] theorem transport_central :
    transport g (central x) = central (g.val * x):= by
  simp [transport_apply,central,conj_shift,fromBlocks_mul_fromRows]
public structure Admissible (p:Panel d C R):Prop where
  one:p.lin.val.toBlocks₁₁ = 1
  zero:p.lin.val.toBlocks₂₁ = 0
namespace Admissible
variable {p} {q:Panel d C R}
theorem mul (hp:p.Admissible) (hq:q.Admissible):(p * q).Admissible :=
  ⟨by simp [toBlocks₁₁_mul,hp.one,hq.one,hq.zero],
   toBlocks₂₁_mul_zero hp.zero hq.zero⟩
theorem inv (hp:p.Admissible):p⁻¹.Admissible:= by
  refine ⟨?_,toBlocks₂₁_units_inv hp.zero⟩
  have h:= congrArg toBlocks₁₁ p.lin.inv_mul
  simpa only [toBlocks₁₁_mul_upper hp.zero,hp.one,Matrix.mul_one,toBlocks₁₁_one] using! h
protected theorem map (hp:p.Admissible) (f:R →+* S):(map f p).Admissible:= by
  constructor
  · change p.lin.val.toBlocks₁₁.map f = 1
    rw [hp.one,Matrix.map_one _ (map_zero _) (map_one _)]
  · change p.lin.val.toBlocks₂₁.map f = 0
    rw [hp.zero,Matrix.map_zero _ (map_zero _)]
protected theorem transport (hp:p.Admissible) (g:GL d R) :
    (transport g p).Admissible:= by
  constructor <;> rw [lin_transport,Units.val_mul,glSum_inv_val] <;>
    simp [toBlocks₁₁_mul,toBlocks₂₁_mul,hp.one,hp.zero]
theorem lin_eq (hp:p.Admissible) :
    p.lin.val = fromBlocks 1 p.lin.val.toBlocks₁₂ 0 p.lin.val.toBlocks₂₂:= by
  rw [← hp.one,← hp.zero,fromBlocks_toBlocks]
theorem central_comm (hp:p.Admissible) (x:Matrix d C R) :
    p * central x = central x * p:= by
  rw [← mul_inv_eq_iff_eq_mul,central,conj_shift,hp.lin_eq]
  simp [fromBlocks_mul_fromRows]
end Admissible
theorem admissible_one:Admissible (1:Panel d C R):= ⟨toBlocks₁₁_one,toBlocks₂₁_one⟩
theorem admissible_yStep:Admissible (yStep C g):= ⟨rfl,rfl⟩
theorem admissible_column:Admissible (column d C z):= ⟨rfl,rfl⟩
theorem admissible_shift (x:Matrix (d ⊕ d) C R):Admissible (shift x) :=
  ⟨toBlocks₁₁_one,toBlocks₂₁_one⟩
public def tier (b:d→ ℕ):d ⊕ d→ ℕ :=
  Sum.elim (fun _ => 0) fun i => b i + 1
variable {b:d→ ℕ} {V:ℕ} [NeZero V]
theorem admissible_upper (hp:p.lin.val.BlockUnitriangular (tier b)):p.Admissible:= by
  constructor
  · rw [← toBlocks₁₁_one (n:= d)]
    exact Matrix.ext fun _ _ => hp (Nat.not_lt_zero _)
  · rw [← toBlocks₂₁_one]
    exact Matrix.ext fun _ _ => hp (Nat.not_lt_zero _)
theorem admissible_tile (T:AGL.Tiling (tier b) V) (a:Panel d C (ZMod V)) :
    (tile T a).Admissible :=
  admissible_upper _ (tile_upper T a)
variable {U H:ℕ}
theorem small_yStep (hH:1 ≤ H) {g:GL d ℤ} (ht:g.val.BlockUnitriangular b)
    (hg:∀ i j,(g.val i j).natAbs ≤ H) :
    Small (tier b) U H (yStep C g):= by
  constructor
  · exact blockUnitriangular_one.fromBlocks (ht.mono fun _ _ hij => Nat.succ_lt_succ hij)
  · rintro (_ | _) (_ | _) <;> simp [Matrix.one_apply,hg]
    split <;> simp [hH]
  · simp
theorem small_column (hH:1 ≤ H) {z:ℤ} (hz:z.natAbs ≤ H) :
    Small (tier b) U H (column d C z):= by
  constructor
  · rintro (_ | _) (_ | _) hij <;> simp [Matrix.one_apply]
    simp [tier] at hij
  · rintro (_ | _) (_ | _) <;> simp [Matrix.one_apply,Matrix.intCast_apply] <;> split <;> simp [hz,hH]
  · simp
theorem small_yShift (hH:1 ≤ H) {x:Matrix d C ℤ} (hx:∀ i c,(x i c).natAbs ≤ U * H) :
    Small (tier b) U H (yShift x) :=
  small_shift hH (by rintro (_ | _) c <;> simp [hx])
theorem small_central (hH:1 ≤ H) {x:Matrix d C ℤ} (hx:∀ i c,(x i c).natAbs ≤ U * H) :
    Small (tier b) U H (central x) :=
  small_shift hH (by rintro (_ | _) c <;> simp [hx])
theorem central_tile [Nonempty C] (T:AGL.Tiling (tier b) V)
    (hw:∀ i,T.w (.inl i) = V) (z:Matrix d C (ZMod V)) (a:Panel d C (ZMod V)) :
    ∃ y:Matrix d C ℤ,(∀ i c,(y i c).natAbs ≤ V) ∧
      tile T (central z * a) = central y * tile T a:= by
  obtain ⟨y,hy,hb,he⟩:= shift_tile (T:= T) (fromRows z 0) (by
    rintro (_ | _) c <;> simp [hw]) a
  refine ⟨y.toRows₁,fun i c => hb (.inl i) c,?_⟩
  have he':y.toRows₂ = 0:= Matrix.ext fun i c => hy (.inr i) c rfl
  simpa only [central,← he',fromRows_toRows] using he
end Position
open Position
public abbrev Payload (d C:Type*) (U:ℕ):= Matrix d C (ZMod U)
variable {d C:Type*} {U V H:ℕ}
public def payloadVal (j:Payload d C U):Matrix d C ℤ :=
  j.map fun x => (x.val:ℤ)
theorem map_payloadVal [NeZero U] (j:Payload d C U) :
    (payloadVal j).map (Int.castRingHom (ZMod U)) = j:= by
  ext; simp [payloadVal]
theorem payloadVal_mem [NeZero U] (j:Payload d C U) (i:d) (c:C) :
    0 ≤ payloadVal j i c ∧ payloadVal j i c < U :=
  ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (j i c).val_lt⟩
variable [Fintype d] [DecidableEq d] [Fintype C]
open Fintype (card)
theorem card_payload [DecidableEq C] [NeZero U] :
    card (Payload d C U) = U ^ (card d * card C):= by
  rw [Fintype.card_congr Matrix.of.symm,Fintype.card_fun,Fintype.card_fun,ZMod.card,
    ← pow_mul,mul_comm]
theorem Position.card_le [NeZero V] :
    card (Position d C (ZMod V)) ≤ V ^ (card d * card d) * V ^ (card d * card C):= by
  classical
  rw [Fintype.card_congr Position.equiv,Fintype.card_prod,← card_payload,← card_payload]
  exact Nat.mul_le_mul_right _ (Fintype.card_le_of_injective _ Units.val_injective)
public structure Atlas (b:d→ ℕ) (C:Type*) [Fintype C] (U V H:ℕ) [NeZero V] where
  dvd:U ∣ V
  two_le:2 ≤ H
  many:2 * card C ≤ H
  tiling:AGL.Tiling b V
  margin:d→ ℕ
  adequate:tiling.Adequate U H margin
  full (i):b i = 0→ tiling.w i = V
variable {b:d→ ℕ} [NeZero U] [NeZero V]
namespace Atlas
variable (A:Atlas b C U V H)
omit [NeZero U] in
theorem exists_atlas (b:d→ ℕ) (C:Type*) [Fintype C] [Nonempty C] {B e:ℕ}
    (hB:2 ≤ B) (hc:2 * card C ≤ B ^ e)
    (hV:U * B ^ AGL.Tiling.exponent (card d) e ∣ V) :
    Nonempty (Atlas b C U V (B ^ e)):= by
  let M:= B ^ AGL.Tiling.exponent (card d) e
  have hp:(V / M) * M = V:= Nat.div_mul_cancel ((dvd_mul_left ..).trans hV)
  obtain ⟨T,m,hT,_,hw⟩ :=
    AGL.Tiling.exists_adequate b e (V/M) hB (V:= V) (dvd_of_eq hp)
  have hU:U ≤ V / M:= Nat.le_div_iff_mul_le (by unfold M; exact Nat.pow_pos (by omega)) |>.mpr
    (Nat.le_of_dvd (NeZero.pos V) hV)
  exact ⟨{
    dvd:= (dvd_mul_right ..).trans hV
    two_le:= (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans hc
    many:= hc
    tiling:= T
    margin:= m
    adequate:= ⟨hT.rare,fun g h h' ho => hT.cost_le g h h' (fun i =>
      (ho i).trans (Nat.mul_le_mul_right _ hU))⟩
    full:= fun i hi => (hw i (by simp [hi])).trans hp
  }⟩
public def read (a:Position d C (ZMod V)):Payload d C U :=
  a.off.map (ZMod.castHom A.dvd (ZMod U))
public abbrev Good:= Interior A.tiling A.margin (C:= C)
public def Coarse :=
  {a:Position d C (ZMod V) //
      A.read a = 0 ∧ ∃ j:Payload d C U,A.Good H (reduce V (shift (payloadVal j)) * a)}
public instance:Finite A.Coarse:= by unfold Coarse; infer_instance
public instance:Fintype A.Coarse:= .ofFinite _
public instance:DecidableEq A.Coarse:= Classical.typeDecidableEq _
public def pack (c:A.Coarse) (j:Payload d C U):Position d C (ZMod V) :=
  reduce V (shift (payloadVal j)) * c.val
omit [NeZero U] in
theorem read_move (x:Matrix d C ℤ) (a:Position d C (ZMod V)) :
    A.read (reduce V (shift x) * a) = x.map (Int.castRingHom _) + A.read a:= by
  ext
  simp only [reduce,map_shift,read,off_shift_mul,Matrix.map_apply,Matrix.add_apply,
    map_add,Int.coe_castRingHom,map_intCast]
theorem read_shift (j:Payload d C U) (a:Position d C (ZMod V)) :
    A.read (reduce V (shift (payloadVal j)) * a) = j + A.read a:= by
  rw [A.read_move,map_payloadVal]
@[simp] theorem read_pack (c:A.Coarse) (j:Payload d C U) :
    A.read (A.pack c j) = j:= by
  rw [pack,A.read_shift,c.property.1,add_zero]
omit [NeZero U] in
theorem move_pack (c:A.Coarse) {i j:Payload d C U} {x:Matrix d C ℤ}
    (hx:x + payloadVal i = payloadVal j) :
    reduce V (shift x) * A.pack c i = A.pack c j:= by
  rw [pack,pack,← hx,shift_add,map_mul,mul_assoc]
theorem pack_injective:Function.Injective2 A.pack:= by
  intro c c' j j' h
  have e:j = j':= by simpa using congrArg A.read h
  subst j'
  exact ⟨Subtype.ext (mul_left_cancel h),rfl⟩
theorem pack_good [Nonempty C] (c:A.Coarse) (j:Payload d C U) {t:ℕ} (ht:t < H) :
    A.Good t (A.pack c j):= by
  obtain ⟨i,hi⟩:= c.property.2
  let x:= payloadVal j - payloadVal i
  have hm:Small b U H (shift x):= by
    have hH:1 ≤ H:= le_trans (by decide) A.two_le
    refine small_shift hH (fun r c => le_trans ?_ (Nat.le_mul_of_pos_right U hH))
    have:= payloadVal_mem i r c
    have:= payloadVal_mem j r c
    dsimp [x]; omega
  rw [← A.move_pack c (show x + payloadVal i = payloadVal j from sub_add_cancel ..)]
  exact (step A.adequate hm (hi.mono ht)).2
theorem exists_pack {a:Position d C (ZMod V)} (ha:A.Good H a) :
    ∃ c,A.pack c (A.read a) = a:= by
  let q:= reduce V (shift (payloadVal (A.read a)))
  have he:reduce V (shift (payloadVal (A.read a))) * (q⁻¹ * a) = a:= mul_inv_cancel_left q a
  refine ⟨⟨q⁻¹ * a,?_,A.read a,he.symm ▸ ha⟩,he⟩
  have:= congrArg A.read he
  rwa [A.read_shift,add_eq_left] at this
omit [NeZero U] in
theorem rare_not_good {M:ℕ} (h:M * card C ≤ H) :
    Rare M (fun a => ¬ A.Good H a) :=
  rare_not_interior A.adequate h
theorem dense [DecidableEq C] :
    card (Position d C (ZMod V)) ≤ 2 * (card A.Coarse * card (Payload d C U)):= by
  classical
  have h:= A.rare_not_good A.many
  rw [Rare,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (A.Good H)] at h
  have hs:card {a // A.Good H a} ≤ card A.Coarse * card (Payload d C U):= by
    rw [← Fintype.card_prod]
    choose e he using fun a:{a // A.Good H a} => A.exists_pack a.property
    refine Fintype.card_le_of_injective (fun a => (e a,A.read a.val)) (fun a b hab =>
      Subtype.ext ?_)
    simpa only [he] using congrArg (fun x => A.pack x.1 x.2) hab
  omega
public instance:Nonempty A.Coarse:= by
  classical
  exact Fintype.card_pos_iff.mp
    (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le A.dense)))
theorem coarse_le :
    card A.Coarse ≤ V ^ (card d * card d) * (V / U) ^ (card d * card C):= by
  classical
  rw [← Nat.mul_le_mul_right_iff (Fintype.card_pos (α:= Payload d C U))]
  conv_rhs => rw [card_payload,mul_assoc,← mul_pow,Nat.div_mul_cancel A.dvd]
  rw [← Fintype.card_prod]
  exact (Fintype.card_le_of_injective _ A.pack_injective.uncurry).trans Position.card_le
open Equiv
section
variable {X B:Type*}
public def control :
    (X→ Position d C ℤ) →* Perm (Position d C (ZMod V) × X × B) where
  toFun f :=
    { toFun:= fun s => (reduce V (f s.2.1) * s.1,s.2)
      invFun:= fun s => ((reduce V (f s.2.1))⁻¹ * s.1,s.2)
      left_inv:= by intro; simp
      right_inv:= by intro; simp }
  map_one':= Perm.ext fun _ => by simp
  map_mul':= fun _ _ => Perm.ext fun _ => by simp [mul_assoc]
omit [NeZero V] [Fintype C] in
@[simp] theorem control_apply (f:X→ Position d C ℤ) (s:Position d C (ZMod V) × X × B) :
    control f s = (reduce V (f s.2.1) * s.1,s.2):= rfl
public def update:Perm (Position d C (ZMod V) × Payload d C U × B) :=
  Function.Involutive.toPerm (fun s => (s.1,A.read s.1 - s.2.1,s.2.2)) (by intro; simp)
omit [NeZero U] in
@[simp] theorem update_apply (s:Position d C (ZMod V) × Payload d C U × B) :
    A.update s = (s.1,A.read s.1 - s.2.1,s.2.2):= rfl
public def exchange:Perm (Position d C (ZMod V) × Payload d C U × B) :=
  control (fun i => shift (-payloadVal i)) * A.update * control (fun j => shift (payloadVal j))
theorem exchange_pack (c:A.Coarse) (i j:Payload d C U) (x:B) :
    A.exchange (A.pack c i,j,x) = (A.pack c j,i,x):= by
  simp only [exchange,Perm.mul_apply,control_apply,update_apply,read_shift,read_pack,
    add_sub_cancel_left]
  rw [← mul_assoc,← map_mul,← shift_add,A.move_pack c (j:= j) (by abel)]
end
end Atlas
end OAT.CurvePeriods.Swap
end
end
end

-- Shared.Matrix.BlockDiagonal
section
section
namespace Matrix
variable {m n I R S:Type*} [DecidableEq I] [Fintype I] [Semiring R]
lemma mulVec_blockDiagonal [Fintype n] (A:I→ Matrix m n R) (x:n × I→ R)
    (a:m) (i:I) :
    (blockDiagonal A *ᵥ x) (a,i) = (A i *ᵥ fun b => x (b,i)) a:= by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply]
lemma vecMul_blockDiagonal [Fintype m] (x:m × I→ R) (A:I→ Matrix m n R)
    (b:n) (i:I) :
    (x ᵥ* blockDiagonal A) (b,i) = ((fun a => x (a,i)) ᵥ* A i) b:= by
  simp [vecMul,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply]
variable [DecidableEq m] [Fintype m]
public def glBlockDiagonal:(I→ GL m R) →* GL (m × I) R :=
  MonoidHom.toHomUnits
    { toFun:= fun x => blockDiagonal fun i => (x i).val
      map_one':= blockDiagonal_one
      map_mul':= fun _ _ => blockDiagonal_mul _ _ }
@[simp] lemma glBlockDiagonal_val (x:I→ GL m R) :
    (glBlockDiagonal x).val = blockDiagonal fun i => (x i).val:= rfl
@[simp] lemma glBlockDiagonal_inv_val (x:I→ GL m R) :
    (glBlockDiagonal x)⁻¹.val = blockDiagonal fun i => (x i)⁻¹.val:= rfl
lemma glBlockDiagonal_injective :
    Function.Injective (glBlockDiagonal (I:= I) (m:= m) (R:= R)):= by
  intro x y h
  rw [Units.ext_iff,glBlockDiagonal_val,glBlockDiagonal_val,blockDiagonal_inj] at h
  exact funext fun i => Units.ext (congrFun h i)
lemma map_glBlockDiagonal {R:Type*} [CommRing R] [CommRing S]
    (f:R →+* S) (x:I→ GL m R) :
    GeneralLinearGroup.map f (glBlockDiagonal x) =
      glBlockDiagonal (fun i => GeneralLinearGroup.map f (x i)) :=
  Units.ext (blockDiagonal_map (fun i => (x i).val) f (map_zero f))
end Matrix
end
end

-- CurvePeriods.Swap.Phase
section
section
noncomputable section
namespace OAT.CurvePeriods.Swap
open Matrix hiding ext map
namespace Position
variable {I d C:Type} [Fintype d] [DecidableEq d]
variable {R S:Type*} [CommRing R] [CommRing S]
variable (p:Panel d C R)
public def block [DecidableEq C]:Matrix (C ⊕ d) (C ⊕ d) R :=
  fromBlocks 1 p.off.toRows₂ᵀ 0 p.lin.val.toBlocks₂₂ᵀ
public def delta:Matrix (C ⊕ d) d R :=
  fromRows p.off.toRows₁ᵀ p.lin.val.toBlocks₁₂ᵀ
public def L (I:Type) [DecidableEq I] [DecidableEq C] :
    Matrix (Clock.Alphabet I C d) (Clock.Alphabet I C d) R :=
  blockDiagonal fun _ => p.block
public def drift (η:Matrix d I R):Clock.Alphabet I C d→ R :=
  fun x => (p.delta * η) x.1 x.2
variable {p}
theorem L_upper [DecidableEq I] [DecidableEq C] (p:Panel d C R) :
    Clock.Upper (p.L I):= Clock.Upper.of_blocks _ _
omit [Fintype d] [DecidableEq d] in
private theorem toRows₁_zero:(0:Matrix (d ⊕ d) C R).toRows₁ = 0:= rfl
omit [Fintype d] [DecidableEq d] in
private theorem toRows₂_zero:(0:Matrix (d ⊕ d) C R).toRows₂ = 0:= rfl
@[simp] theorem block_one [DecidableEq C] :
    (1:Panel d C R).block = 1:= by simp [block,toRows₂_zero,toBlocks₂₂_one,fromBlocks_one]
@[simp] theorem delta_one:(1:Panel d C R).delta = 0:= by simp [delta,toRows₁_zero,toBlocks₁₂_one]
@[simp] theorem L_one [DecidableEq I] [DecidableEq C]:(1:Panel d C R).L I = 1:= by
  simp only [L,block_one]; exact blockDiagonal_one
@[simp] theorem drift_one (η:Matrix d I R):(1:Panel d C R).drift η = 0:= by
  funext; simp [drift]
variable (q:Panel d C R)
theorem off_mul' (hp:p.Admissible) :
    (p * q).off = fromRows
      (p.off.toRows₁ + (q.off.toRows₁ + p.lin.val.toBlocks₁₂ * q.off.toRows₂))
      (p.off.toRows₂ + p.lin.val.toBlocks₂₂ * q.off.toRows₂):= by
  rw [off_mul,← add_fromRows,fromRows_toRows]
  conv_lhs => rw [hp.lin_eq,← fromRows_toRows q.off,fromBlocks_mul_fromRows]
  simp
section
variable [Fintype C] [DecidableEq C]
theorem block_mul (hp:p.Admissible):(p * q).block = q.block * p.block:= by
  unfold block
  rw [off_mul' q hp]
  simp [fromBlocks_multiply,toBlocks₂₂_mul,hp.zero]
theorem delta_mul (hp:p.Admissible):(p * q).delta = q.block * p.delta + q.delta:= by
  unfold delta block
  rw [off_mul' q hp]
  simp [fromBlocks_mul_fromRows,toBlocks₁₂_mul,hp.one]
  ext (x | x) y <;> simp [add_comm,add_left_comm,add_assoc]
variable [Fintype I] [DecidableEq I]
theorem L_mul (hp:p.Admissible) :
    (p * q).L I = q.L I * p.L I:= by
  simp only [L,block_mul q hp,← blockDiagonal_mul]
theorem drift_mul (hp:p.Admissible) (η:Matrix d I R) :
    (p * q).drift η = q.L I *ᵥ p.drift η + q.drift η:= by
  funext ⟨x,i⟩
  rw [Pi.add_apply,L,mulVec_blockDiagonal,drift,delta_mul q hp,
    Matrix.add_mul,Matrix.mul_assoc]
  rfl
end
variable (f:R →+* S)
theorem map_block [DecidableEq C] :
    q.block.map f = (map f q).block:= by
  rw [block,fromBlocks_map,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]
  rfl
theorem map_delta:q.delta.map f = (map f q).delta:= by
  rw [delta,fromRows_map]
  rfl
theorem map_L [DecidableEq C] [DecidableEq I] :
    (q.L I).map f = (map f q).L I:= by
  simp only [L,blockDiagonal_map _ f (map_zero _),map_block]
theorem map_drift (η:Matrix d I R) :
    f ∘ q.drift η = (map f q).drift (η.map f):= by
  unfold drift
  rw [← map_delta,← Matrix.map_mul]
  rfl
@[simp] theorem block_central [DecidableEq C] (x:Matrix d C R) :
    (central x).block = 1:= by simp [block,toRows₂_zero,toBlocks₂₂_one,fromBlocks_one]
@[simp] theorem delta_central (x:Matrix d C R) :
    (central x).delta = fromRows xᵀ 0:= by simp [delta,toRows₁_zero,toBlocks₁₂_one]
@[simp] theorem L_central [DecidableEq C] [DecidableEq I] (x:Matrix d C R) :
    (central x).L I = 1:= by
  simp only [L,block_central]; exact blockDiagonal_one
theorem drift_central (x:Matrix d C R) (η:Matrix d I R) :
    (central x).drift η = fun y => fromRows (xᵀ * η) (0:Matrix d I R) y.1 y.2:= by
  unfold drift
  rw [delta_central,fromRows_mul,Matrix.zero_mul]
@[simp] theorem delta_yStep (g:GL d R) :
    (yStep C g).delta = 0:= by simp [delta,toRows₁_zero,toBlocks₁₂_one]
@[simp] theorem drift_yStep (g:GL d R) (η:Matrix d I R) :
    (yStep C g).drift η = 0:= by funext; simp [drift]
theorem block_yStep [DecidableEq C] (g:GL d R) :
    (yStep C g).block = fromBlocks 1 0 0 g.valᵀ:= by simp [block,toRows₂_zero,toBlocks₂₂_one,fromBlocks_one]
theorem L_yStep [DecidableEq C] [DecidableEq I] (g:GL d R) :
    (yStep C g).L I = Clock.yMat C (fun _ => g.valᵀ):= by
  simp [L,Clock.yMat_eq,block_yStep]
end Position
open NumberField Position
public abbrev Phase (d C:Type):= Matrix (d ⊕ d) C ℤ
variable {K d C:Type} [Field K] [Fintype d] [DecidableEq d]
variable (A:Arm K d) (v:InfinitePlace K)
public inductive Simple where
  | col (z:ℤ)
  | row (a:d→ ℤ) (ha:a ∈ A.units) (i:d ⊕ d) (k:ℤ)
public inductive Cmd where
  | plain (cmd:Simple A)
  | loop (g:GL d ℤ) (hg:g.val ∈ A.loop v)
variable {A v}
public def Simple.step (cmd:Simple A) (x:Phase d C):Panel d C ℤ :=
  match cmd with
  | .col z => column d C z
  | .row a _ i k => yShift (vecMulVec (k • a) (x i))
public def Cmd.step (cmd:Cmd A v) (x:Phase d C):Panel d C ℤ :=
  match cmd with
  | .plain cmd => cmd.step x
  | .loop g _ => yStep C g
namespace Simple
theorem admissible (cmd:Simple A) (x:Phase d C):(cmd.step x).Admissible:= by
  cases cmd
  · exact admissible_column _
  · exact admissible_shift _
public def bound:Simple A→ ℕ
  | .col z => z.natAbs + 1
  | .row a _ _ k => (Finset.univ.sup fun j => ((k • a) j).natAbs) + 1
theorem small (cmd:Simple A) {U H:ℕ} (h:cmd.bound ≤ H)
    {x:Phase d C} (hx:∀ i c,(x i c).natAbs ≤ U) :
    (cmd.step x).Small (tier A.grade) U H:= by
  cases cmd with
  | col z =>
    rw [bound] at h
    exact small_column (by omega) (by omega)
  | row a _ i k =>
    rw [bound] at h
    refine small_yShift (by omega) fun j c => ?_
    rw [vecMulVec_apply,Int.natAbs_mul,Nat.mul_comm]
    exact Nat.mul_le_mul (hx _ _) ((Finset.le_sup (Finset.mem_univ j)).trans (Nat.le_of_lt h))
theorem stable (cmd:Simple A) {R:Type*} [CommRing R]
    (g:GL d R)
    (hg:∀ a ∈ A.units,g.val *ᵥ (fun j => (a j:R)) = fun j => (a j:R))
    (x:Phase d C) :
    transport g (Position.map (Int.castRingHom _) (cmd.step x)) =
      Position.map (Int.castRingHom _) (cmd.step x):= by
  cases cmd with
  | col z => simp [step]
  | row a ha i k =>
    have e:(vecMulVec (k • a) (x i)).map (Int.castRingHom R) =
        vecMulVec ((k:R) • fun j => (a j:R)) (fun c => (x i c:R)):= by
      ext; rw [map_apply,vecMulVec_apply,vecMulVec_apply,Pi.smul_apply]; simp
    rw [step,map_yShift,transport_yShift,e,mul_vecMulVec,mulVec_smul,hg _ ha]
end Simple
namespace Cmd
public def run (l:List (Cmd A v)) (x:Phase d C):Panel d C ℤ :=
  (l.map fun cmd => cmd.step x).prod
@[simp] theorem run_nil (x:Phase d C):run (A:= A) (v:= v) [] x = 1:= rfl
theorem run_cons (cmd:Cmd A v) (l) (x:Phase d C) :
    run (cmd :: l) x = cmd.step x * run l x:= rfl
theorem run_append (l r:List (Cmd A v)) (x:Phase d C) :
    run (l ++ r) x = run l x * run r x:= by simp [run]
variable (A v)
public def Reach (f:∀ C,Phase d C→ Panel d C ℤ):Prop :=
  ∃ l:List (Cmd A v),∀ C x,run l x = f C x
variable {A v}
namespace Reach
variable {f f':∀ C,Phase d C→ Panel d C ℤ}
theorem congr (h:Reach A v f) (e:∀ C x,f C x = f' C x):Reach A v f' :=
  (funext fun C => funext (e C)) ▸ h
theorem step (cmd:Cmd A v):Reach A v (fun _ => cmd.step) :=
  ⟨[cmd],by simp [run_cons]⟩
theorem one:Reach A v (fun _ _ => 1):= ⟨[],by simp⟩
theorem mul (h:Reach A v f) (h':Reach A v f') :
    Reach A v (fun C x => f C x * f' C x):= by
  obtain ⟨l,hl⟩:= h
  obtain ⟨r,hr⟩:= h'
  exact ⟨l ++ r,fun C x => by rw [run_append,hl,hr]⟩
theorem col (z:ℤ):Reach A v (fun C _ => column d C z) :=
  step (.plain (.col z))
theorem loop (g:GL d ℤ) (hg:g.val ∈ A.loop v) :
    Reach A v (fun C _ => yStep C g) :=
  step (.loop g hg)
theorem loop_conj {y:∀ C,Phase d C→ Matrix d C ℤ}
    (h:Reach A v (fun C x => yShift (y C x)))
    {g:Matrix d d ℤ} (hg:g ∈ A.loop v) :
    Reach A v (fun C x => yShift (g * y C x)):= by
  let u:= (A.loop_tri hg).isUnit.unit
  have hi:u⁻¹.val ∈ A.loop v:= by simpa [u] using A.loop_inv hg
  refine (((loop u hg).mul h).mul (loop u⁻¹ hi)).congr fun C x => ?_
  rw [map_inv,yStep_yShift]
  rfl
theorem loops {y:∀ C,Phase d C→ Matrix d C ℤ}
    (h:Reach A v (fun C x => yShift (y C x)))
    {l:List (Matrix d d ℤ)} (hl:∀ g ∈ l,g ∈ A.loop v) :
    Reach A v (fun C x => yShift (l.prod * y C x)):= by
  induction l with
  | nil => simpa
  | cons g l ih =>
    simp only [List.prod_cons,Matrix.mul_assoc]
    exact (ih (fun _ hj => hl _ (List.mem_cons_of_mem _ hj))).loop_conj
      (hl g List.mem_cons_self)
variable (A v)
theorem row (i:d ⊕ d) (a:d→ ℤ) :
    Reach A v (fun _ x => yShift (vecMulVec a (x i))):= by
  suffices ∀ k:ℤ,Reach A v (fun _ x => yShift (vecMulVec (k • a) (x i))) from
    by simpa only [one_smul] using this 1
  have h:a ∈ (⊤:Submodule ℤ (d→ ℤ)):= trivial
  rw [← A.span v] at h
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,hl,b,hb,rfl⟩:= ha
    intro k
    have:Reach A v (fun _ x => yShift (vecMulVec (k • b) (x i))) :=
      step (.plain (.row b hb i k))
    exact (this.loops hl).congr fun C x => by rw [mul_vecMulVec,mulVec_smul]
  | zero => intro k; exact one.congr fun _ _ => by simp
  | add _ _ _ _ ha hb =>
    intro k
    exact ((ha k).mul (hb k)).congr fun _ _ => by rw [smul_add,add_vecMulVec,yShift_add]
  | smul z _ _ ha =>
    intro k
    exact (ha (k * z)).congr fun _ _ => by rw [mul_smul]
theorem rows (z:Matrix d (d ⊕ d) ℤ) :
    Reach A v (fun _ x => yShift (z * x)):= by
  have h (s:Finset (d ⊕ d)) :
      Reach A v (fun _ x => yShift (∑ i ∈ s,vecMulVec (z.col i) (x i))):= by
    induction s using Finset.induction_on with
    | empty => simpa using (one (A:= A) (v:= v))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi,yShift_add]
      exact (row A v _ _).mul ih
  refine (h Finset.univ).congr fun C x => congrArg yShift ?_
  exact Matrix.ext fun _ _ => Matrix.sum_apply ..
theorem phase :
    Reach A v (fun _ x => shift x):= by
  refine ((((col 1).mul (rows A v (fromCols 1 0))).mul (col (-1))).mul
    (rows A v (fromCols (-1) 1))).congr fun C x => ?_
  rw [← fromRows_toRows x]
  simp only [fromCols_mul_fromRows,Matrix.one_mul,Matrix.zero_mul,Matrix.neg_mul,
    add_zero,shift_fromRows_eq,neg_add_eq_sub]
end Reach
public def program (A:Arm K d) (v:InfinitePlace K):List (Cmd A v) :=
  Classical.choose (Reach.phase A v)
theorem run_program (A:Arm K d) (v:InfinitePlace K) (x:Phase d C) :
    run (program A v) x = shift x :=
  Classical.choose_spec (Reach.phase A v) C x
end Cmd
public abbrev Label (d C:Type) [Fintype d] [DecidableEq d] (V:ℕ):= Panel d C (ZMod V)
public abbrev Carrier (d C:Type) (U:ℕ):= Payload (d ⊕ d) C U
public abbrev Sheet (d C:Type) [Fintype d] [DecidableEq d] (U V:ℕ) :=
  Label d C V × Carrier d C U
open Equiv
variable {U V H:ℕ} {B:Type}
public def sheetAction:GL d (ZMod V) →* Perm (Sheet d C U V) where
  toFun g:= prodCongr (Equiv.mulLeft (yStep C g)) (.refl _)
  map_one':= Perm.ext fun s => by simp
  map_mul' g h:= Perm.ext fun s => by simp [Prod.map]
@[simp] theorem sheetAction_apply (g:GL d (ZMod V)) (s:Sheet d C U V) :
    sheetAction g s = (yStep C g * s.1,s.2):= rfl
theorem sheetAction_free (s:Sheet d C U V) :
    Function.Injective (fun g => sheetAction g s) :=
  fun _ _ e => yStep_injective (mul_right_cancel (congrArg Prod.fst e))
public def controlled :
    (Carrier d C U→ Panel d C ℤ) →* Perm (Sheet d C U V × B) :=
  (prodAssoc ..).symm.permCongrHom.toMonoidHom.comp Atlas.control
@[simp] theorem controlled_apply (f:Carrier d C U→ Panel d C ℤ) (s:Sheet d C U V × B) :
    controlled f s = ((reduce V (f s.1.2) * s.1.1,s.1.2),s.2):= rfl
theorem controlled_loop (g:GL d ℤ) :
    controlled (fun _ => yStep C g) =
      (sheetAction (GeneralLinearGroup.map (Int.castRingHom (ZMod V)) g)).prodCongr
        (.refl B) (α₁:= Sheet d C U V):= by
  exact Perm.ext fun s => by simp [reduce,Prod.map]
variable [Fintype C] [NeZero V] {b:d→ ℕ} (T:Atlas (tier b) C U V H)
public def update:Perm (Sheet d C U V × B) :=
  (prodAssoc ..).symm.permCongrHom T.update
@[simp] theorem update_apply (s:Sheet d C U V × B) :
    update T s = ((s.1.1,T.read s.1.1 - s.1.2),s.2):= rfl
public def swap:Perm (Sheet d C U V × B) :=
  (prodAssoc ..).symm.permCongrHom T.exchange
theorem swap_pack [NeZero U] (c:T.Coarse) (i j:Carrier d C U) (x:B) :
    swap T ((T.pack c i,j),x) = ((T.pack c j,i),x) :=
  congrArg ((prodAssoc ..).symm) (T.exchange_pack c i j x)
theorem swap_eq :
    swap T (B:= B) = controlled (fun i => shift (-payloadVal i)) *
      update T * controlled (fun i => shift (payloadVal i)):= by
  rw [swap,Atlas.exchange,map_mul,map_mul]
  rfl
variable (A v) [NeZero U]
public def length:ℕ :=
  (Cmd.program A v).length + 1 + (Cmd.program A v).length
theorem induction_swap
    (works:ℕ→ Perm (Sheet d C U V × B)→ Prop)
    (one:works 0 1)
    (mul:∀ {m n f g},works m f→ works n g→ works (m + n) (f * g))
    (upd:works 1 (update T))
    (step:∀ cmd ∈ Cmd.program A v,∀ x:Carrier d C U→ Phase d C,
      (∀ j i c,(x j i c).natAbs ≤ U) →
      works 1 (controlled (fun j => cmd.step (x j)))) :
    works (length A v) (swap T):= by
  have move (x:Carrier d C U→ Phase d C) (hx:∀ j i c,(x j i c).natAbs ≤ U) :
      works (Cmd.program A v).length (controlled (fun j => shift (x j))):= by
    simp_rw [← Cmd.run_program A v]
    generalize Cmd.program A v = l at step ⊢
    induction l with
    | nil =>
      change works _ (controlled 1)
      simpa
    | cons cmd l ih =>
      simp only [List.length_cons,Cmd.run_cons]
      rw [Nat.add_comm]
      change works _ (controlled ((fun j => cmd.step (x j)) * (fun j => Cmd.run l (x j))))
      rw [map_mul]
      exact mul (step cmd List.mem_cons_self x hx)
        (ih fun cmd' hc => step cmd' (List.mem_cons_of_mem _ hc))
  have h (j:Carrier d C U) (i:d ⊕ d) (c:C) :
      (payloadVal j i c).natAbs ≤ U:= by
    have:= payloadVal_mem j i c
    omega
  rw [swap_eq]
  exact mul (mul (move _ fun j i c => by simpa using h j i c) upd) (move _ h)
end OAT.CurvePeriods.Swap
end
end
end

-- CurvePeriods.Swap.Gauges
section
section
noncomputable section
namespace OAT.CurvePeriods.Swap
open Matrix hiding ext map
open Bridge NumberField Pace Filter
namespace Position
variable {I C d:Type} [Fintype I] [Fintype C] [Fintype d]
variable [DecidableEq I] [DecidableEq C] [DecidableEq d]
variable {R S:Type*} [CommRing R] [CommRing S]
variable (p:Panel d C R) (k:Clock I C d) (η:Matrix d I R)
public def act:Matrix k.Idx k.Idx R :=
  k.aff (p.L I) (p.drift η)
theorem act_mul {p:Panel d C R} (hp:p.Admissible) (q:Panel d C R) :
    (p * q).act k η = p.act k η * q.act k η:= by
  unfold act
  rw [Clock.aff_mul k q.L_upper,L_mul q hp,drift_mul q hp]
@[simp] theorem act_one:(1:Panel d C R).act k η = 1:= by simp [act]
theorem map_act (f:R →+* S) :
    (p.act k η).map f = (map f p).act k (η.map f):= by
  unfold act
  rw [Clock.aff_map,map_L,map_drift]
theorem act_yStep (g:GL d R) :
    (yStep C g).act k η = k.yLift (fun _ => g.valᵀ):= by
  rw [act,L_yStep,drift_yStep]
  rfl
theorem act_central (x:Matrix d C R) :
    (central x).act k η = k.shift ((central x).drift η):= by
  rw [Clock.shift_eq,act,L_central]
public def gauge (hp:p.Admissible):Clock.Gauge I C d R :=
  Clock.Gauge.ofAffine (v:= p.drift η) (w:= p⁻¹.drift η)
    p.L_upper p⁻¹.L_upper
    (by rw [← L_mul p hp.inv,inv_mul_cancel,L_one])
    (by rw [← drift_mul p hp.inv,inv_mul_cancel,drift_one])
theorem gauge_g (hp:p.Admissible):(p.gauge η hp).g k = p.act k η:= rfl
end Position
open Arith Position
open Seed (Cells)
public abbrev Emb:= qbar →+* ℂ
public abbrev inclusion:Emb:= algebraMap qbar ℂ
public abbrev IntPoly (L:ℕ):= MvPolynomial (Vars L) ℤ
variable {K d:Type} [Field K] [Fintype d] [DecidableEq d]
public structure Stage (A:Arm K d) (L U V H:ℕ) [NeZero V] where
  i:RootI K
  v:InfinitePlace K
  T:Atlas (tier A.grade) (Cells L) U V H
  outer:Matrix d (Samples L) (IntPoly L)
namespace Stage
variable {A:Arm K d} {L U V H:ℕ} [NeZero V]
variable (S:Stage A L U V H) (σ:Emb) (a:Label d (Cells L) V)
public def η:Matrix d (Samples L) (Poly L) :=
  S.outer.map (MvPolynomial.map (Int.castRingHom ℂ))
public def orient:GL d (ZMod V):= (A.orient_unit S.v σ V).unit
@[simp] theorem orient_inclusion:S.orient inclusion = 1:= Units.ext (A.orient_high ..)
public def Nice (t:ℕ) (a:Label d (Cells L) V):Prop :=
  S.T.Good t (transport (S.orient σ) a)
variable {S σ a} in
theorem nice_mono {s t:ℕ} (h:s ≤ t) (ha:S.Nice σ t a) :
    S.Nice σ s a:= Interior.mono ha h
public def lift:Panel d (Cells L) ℤ :=
  tile S.T.tiling (transport (S.orient σ) a)
theorem admissible_lift:(S.lift σ a).Admissible:= admissible_tile ..
include S in
theorem horizon:1 ≤ H:= le_trans (by decide) S.T.two_le
theorem nice_inclusion_pack [NeZero U] (c:S.T.Coarse)
    (j:Carrier d (Cells L) U) {t:ℕ} (ht:t < H) :
    S.Nice inclusion t (S.T.pack c j):= by
  simpa only [Nice,orient_inclusion,transport_one] using S.T.pack_good c j ht
theorem rare_not_nice {M:ℕ} (h:M * Fintype.card (Cells L) ≤ H) :
    Rare M (fun a => ¬ S.Nice σ H a) :=
  (S.T.rare_not_good h).equiv (transport (S.orient σ)).toEquiv
variable [NumberField K]
public def place:InfinitePlace K:= S.i.move S.v σ
@[simp] theorem place_inclusion:S.place inclusion = S.v :=
  RootI.move_algebraMap ..
public def frame:GL d ℂ:= (A.cmp.unit (S.place σ)).unit
public def dR:Panel d (Cells L) ℤ →* Panel d (Cells L) (Poly L) :=
  (Position.map MvPolynomial.C).comp
    ((transport (S.frame σ)).toMonoidHom.comp (Position.map (Int.castRingHom ℂ)))
variable (p:Panel d (Cells L) ℤ)
theorem dR_apply :
    S.dR σ p = Position.map MvPolynomial.C
      (transport (S.frame σ) (Position.map (Int.castRingHom ℂ) p)):= rfl
variable {p} in
theorem admissible_dR (hp:p.Admissible):(S.dR σ p).Admissible :=
  ((hp.map _).transport (S.frame σ)).map _
variable (k:StageClock L d)
public def image:Matrix k.Idx k.Idx (Poly L) :=
  (S.dR σ p).act k S.η
variable {p} in
theorem image_mul (hp:p.Admissible) (q:Panel d (Cells L) ℤ) :
    S.image σ (p * q) k = S.image σ p k * S.image σ q k:= by
  unfold image
  rw [map_mul,act_mul _ _ (S.admissible_dR σ hp)]
public def gauge:StageGauge L d :=
  (S.dR σ (S.lift σ a)).gauge S.η (S.admissible_dR σ (S.admissible_lift σ a))
theorem gauge_g:(S.gauge σ a).g k = S.image σ (S.lift σ a) k:= rfl
public def Bounded (p:Pace L):Prop :=
  ∀ a,GaugeBound p (aMask p d) (S.gauge inclusion a) ∧
       GaugeBound p (cMask p d) (S.gauge inclusion a)
theorem eventually_bounded:∀ᶠ p in fast L,S.Bounded p:= by
  unfold Bounded
  rw [eventually_all]
  intro a
  let g:= S.dR inclusion (S.lift inclusion a)
  have hg:g.Admissible:= S.admissible_dR inclusion (S.admissible_lift inclusion a)
  have h (k:Pace L→ StageClock L d) (hk:LightMask k) :
      ∀ᶠ p in fast L,GaugeBound p (k p) (S.gauge inclusion a) :=
    hk.gaugeBound g.L_upper g⁻¹.L_upper
      (by rw [← L_mul g hg.inv,inv_mul_cancel,L_one])
      (by rw [← drift_mul g hg.inv,inv_mul_cancel,drift_one])
  exact (h _ (light_aMask L d)).and (h _ (light_cMask L d))
public def Traverses (a b:Label d (Cells L) V) {k:StageClock L d}
    (M:Matrix k.Idx k.Idx (Poly L)):Prop :=
  ∀ t,S.Nice σ (t + 1) a →
    S.Nice σ t b ∧ M * (S.gauge σ a).g k = (S.gauge σ b).g k
theorem traverses_one:S.Traverses σ a a (k:= k) 1 :=
  fun t ha => ⟨nice_mono (Nat.le_succ t) ha,one_mul _⟩
variable {S σ a p} in
theorem traverses_step {b:Label d (Cells L) V}
    (hp:p.Small (tier A.grade) U H)
    (he:transport (S.orient σ) b = reduce V p * transport (S.orient σ) a) :
    S.Traverses σ a b (S.image σ p k):= by
  intro t ha
  obtain ⟨htile,hb⟩:= step S.T.adequate hp ha
  rw [← he] at htile hb
  change S.lift σ b = p * S.lift σ a at htile
  refine ⟨hb,?_⟩
  rw [gauge_g,gauge_g,htile,image_mul _ _ _ (admissible_upper _ hp.upper)]
public def direct:Matrix k.Idx k.Idx (IntPoly L) :=
  (Position.map (Int.castRingHom _) p).act k S.outer
private theorem map_int {R W:Type*} [CommRing R] [CommRing W] (f:R →+* W) :
    Position.map f (Position.map (Int.castRingHom _) p) = Position.map (Int.castRingHom _) p:= by
  apply Position.ext <;> ext <;> simp
omit [NumberField K] in
theorem map_direct :
    (S.direct p k).map (MvPolynomial.map (Int.castRingHom ℂ)) =
      (Position.map (Int.castRingHom _) p).act k S.η:= by
  rw [direct,map_act,map_int]
  rfl
variable (cmd:Simple A) (x:Phase d (Cells L))
theorem dR_simple :
    S.dR σ (cmd.step x) = Position.map (Int.castRingHom _) (cmd.step x):= by
  rw [dR_apply,cmd.stable _ (fun _ h => A.fixed h (S.place σ)),map_int]
variable {x} in
theorem traverses_simple (hb:cmd.bound ≤ H) (hx:∀ i c,(x i c).natAbs ≤ U) :
    S.Traverses σ a (reduce V (cmd.step x) * a)
      ((S.direct (cmd.step x) k).map (MvPolynomial.map (Int.castRingHom ℂ))):= by
  rw [map_direct,← S.dR_simple σ]
  refine traverses_step k (cmd.small hb hx) ?_
  rw [map_mul,reduce,cmd.stable _ (fun _ h => A.orient_fixed h S.v σ V)]
section
open scoped Matrix.Norms.Operator OAT.MvPolynomialNorm
public def SmallBound (p:Pace L):Prop :=
  ∀ q:Panel d (Cells L) ℤ,q.Small (tier A.grade) U H →
    ‖(S.direct q (aMask p d)).map (MvPolynomial.map (Int.castRingHom ℂ))‖ ≤ Real.exp p.light
omit [NumberField K] in
theorem eventually_smallBound:∀ᶠ p in fast L,S.SmallBound p:= by
  let s:= {q:Panel d (Cells L) ℤ | q.Small (tier A.grade) U H}
  have:s.Finite:= by
    let up {n:ℕ} {x:ℤ} (h:x.natAbs ≤ n):↥(Set.Icc (-(n:ℤ)) (n:ℤ)) :=
      ⟨x,by rw [Set.mem_Icc]; omega⟩
    refine Finite.of_injective (fun q:s =>
      ((fun i j => up (q.property.lin i j)),fun i c => up (q.property.off i c))) ?_
    intro q r e
    exact Subtype.ext (Position.ext
      (Units.ext (Matrix.ext fun i j => congrArg (fun z => (z.1 i j).val) e))
      (Matrix.ext fun i c => congrArg (fun z => (z.2 i c).val) e))
  unfold SmallBound
  refine (eventually_all_finite this).mpr (fun q _ => ?_)
  simp_rw [map_direct]
  exact ((light_aMask L d).aff _ _).bound_one
end
theorem image_loop (p:Pace L) (g:GL d ℤ) :
    S.image σ (yStep (Cells L) g) (aMask p d) =
      (Loop.action A (S.place σ) p g).map MvPolynomial.C:= by
  rw [image,dR_apply,map_yStep,transport_yStep,map_yStep,act_yStep,
    Loop.action,Clock.yLift_map]
  congr 1
  have e:Loop.dR A (S.place σ) g =
      (S.frame σ * GeneralLinearGroup.map (Int.castRingHom ℂ) g * (S.frame σ)⁻¹).val:= by
    simp [Loop.dR,frame]
  rw [e]
  rfl
omit [NumberField K] in
theorem orient_step (g:GL d ℤ) :
    S.orient σ * Loop.step A S.v V σ g * (S.orient σ)⁻¹ = Loop.reduce V g:= by
  unfold orient Loop.step; group
variable (p':Pace L)
theorem traverses_loop {g:GL d ℤ} (hg:Loop.Allowed A H g) :
    S.Traverses σ a (yStep _ (Loop.step A S.v V σ g) * a)
      ((Loop.action A (S.place σ) p' g).map MvPolynomial.C):= by
  rw [← S.image_loop σ]
  refine traverses_step _ (small_yStep S.horizon hg.1 hg.2) ?_
  rw [map_mul,transport_yStep,S.orient_step,reduce,map_yStep]
  rfl
theorem traverses_loop_high {g:GL d ℤ} (hg:Loop.Allowed A H g) :
    S.Traverses inclusion a (yStep _ (Loop.reduce V g) * a)
      ((Loop.action A S.v p' g).map MvPolynomial.C):= by
  simpa only [place_inclusion,inclusion,Loop.step_high] using S.traverses_loop inclusion a p' hg
public def displacement (x:Matrix d (Cells L) ℤ) :
    Clock.Alphabet (Samples L) (Cells L) d→ Poly L :=
  let y:= (A.cmp.mat (S.place σ) * x.map (Int.castRingHom ℂ)).map MvPolynomial.C
  fun z => fromRows (yᵀ * S.η) (0:Matrix d (Samples L) (Poly L)) z.1 z.2
theorem image_central (x:Matrix d (Cells L) ℤ) :
    S.image σ (central x) k = k.shift (S.displacement σ x):= by
  rw [image,dR_apply,map_central,transport_central,map_central,act_central,drift_central]
  rfl
variable {S σ a} {b:Label d (Cells L) V} {z:Matrix d (Cells L) ℤ}
theorem shift_of_lift (h:S.lift σ a = central z * S.lift σ b) :
    (S.gauge σ a).g k =
      (S.gauge σ b).g k * k.shift (S.displacement σ z):= by
  rw [gauge_g,gauge_g,h,← (S.admissible_lift σ b).central_comm,
    S.image_mul σ k (S.admissible_lift σ b),image_central]
theorem shift_high (h:a = reduce V (central z) * b)
    (hb:S.Nice inclusion 1 b) (hz:∀ i c,(z i c).natAbs ≤ U) :
    (S.gauge inclusion a).g k =
      (S.gauge inclusion b).g k * k.shift (S.displacement inclusion z):= by
  have hs:= small_central (b:= A.grade) S.horizon
    (fun i c => (hz i c).trans (Nat.le_mul_of_pos_right _ S.horizon))
  apply shift_of_lift
  simp only [Nice,orient_inclusion,transport_one] at hb
  simp only [h,lift,orient_inclusion,transport_one]
  exact (step (t:= 0) S.T.adequate hs hb).1
variable (S σ)
theorem shift_low (h:a = reduce V (central z) * b) :
    ∃ y:Matrix d (Cells L) ℤ,(∀ i c,(y i c).natAbs ≤ V) ∧
      (S.gauge σ a).g k =
        (S.gauge σ b).g k * k.shift (S.displacement σ y):= by
  let x:= (S.orient σ).val * z.map (Int.castRingHom _)
  obtain ⟨y,hy,he⟩:= central_tile S.T.tiling (fun i => S.T.full _ rfl)
    x (transport (S.orient σ) b)
  refine ⟨y,hy,shift_of_lift _ ?_⟩
  rw [lift,h,map_mul,reduce,map_central,transport_central]
  exact he
end Stage
end OAT.CurvePeriods.Swap
end
end
end

-- CurvePeriods.Swap.Protocol
section
section
noncomputable section
namespace OAT.CurvePeriods.Swap
open Arith Bridge NumberField Pace
open Real (exp)
open scoped Matrix Matrix.Norms.Operator OAT.MvPolynomialNorm
open Matrix (Precise permMatrixHom)
open MvPolynomial (C)
variable {L:ℕ}
section
variable (p:Pace L)
public def precision:ℝ:= (lam L)⁻¹ ^ 3 * p.N
public def faultPrecision:ℝ:= 5 * M p
public def expense:ℝ:= Loop.cost p + 2 + p.light
theorem precision_nonneg:0 ≤ precision p:= by unfold precision lam; positivity
theorem light_nonneg:0 ≤ p.light:= by unfold light; positivity
theorem cost_nonneg:0 ≤ Loop.cost p:= by unfold Loop.cost lam; positivity
theorem light_le_expense:p.light ≤ expense p :=
  le_add_of_nonneg_left (add_nonneg (cost_nonneg p) (by norm_num))
theorem expense_nonneg:0 ≤ expense p:= (light_nonneg p).trans (light_le_expense p)
public def addition (n:ℕ):Samples L→ ℕ :=
  n • (Loop.allowance p + Loop.allowance p)
theorem addition_add (m n:ℕ):addition p (m + n) = addition p m + addition p n :=
  add_smul ..
theorem addition_one:addition p 1 = Loop.allowance p + Loop.allowance p:= one_smul ..
public def thin (L:ℕ) (ι:Type) [Fintype ι]:ℝ :=
  exp (-200 * R L) * Fintype.card ι
end
public structure Frames (L:ℕ) (d r:Type) [Fintype d] [DecidableEq d] where
  G:Emb→ r→ StageGauge L d
  Nice:Emb→ ℕ→ r→ Prop
public abbrev Block (p:Pace L) (d:Type) :=
  Matrix (aMask p d).Idx (aMask p d).Idx (Poly L)
variable {d r:Type} [Fintype d] [DecidableEq d]
namespace Frames
variable (F:Frames L d r) {p:Pace L} (σ:Emb)
public def resid (x y:r) (A:Block p d):Block p d :=
  (F.G σ x).back _ * A * (F.G σ y).g _
theorem of_resid (x y:r) (A:Block p d) :
    (F.G σ x).g _ * F.resid σ x y A * (F.G σ y).back _ = A:= by
  rw [resid,← mul_assoc,← mul_assoc,Clock.Gauge.g_back,one_mul,
    mul_assoc,Clock.Gauge.g_back,mul_one]
theorem resid_zero (x y:r):F.resid σ x y (0:Block p d) = 0:= by
  simp [resid]
theorem resid_add (x y:r) (A B:Block p d) :
    F.resid σ x y (A + B) = F.resid σ x y A + F.resid σ x y B:= by
  simp [resid,mul_add,add_mul]
theorem resid_smul (x y:r) (c:Poly L) (A:Block p d) :
    F.resid σ x y (c • A) = c • F.resid σ x y A:= by
  simp [resid]
theorem resid_mul (x y z:r) (A B:Block p d) :
    F.resid σ x z (A * B) = F.resid σ x y A * F.resid σ y z B:= by
  simp only [resid,mul_assoc]
  rw [← mul_assoc ((F.G σ y).g _),Clock.Gauge.g_back,one_mul]
public def Transit (n:ℕ) (x y:r) (A:Block p d):Prop :=
  ∀ t,F.Nice σ (t + n) y →
    F.Nice σ t x ∧ A * (F.G σ y).g _ = (F.G σ x).g _
variable (p)
public def High (n:ℕ) (x y:r) (A:Block p d) (a:ℂ):Prop :=
  ∀ t,F.Nice inclusion (t + n) y →
    F.resid inclusion x y A = (C a:Poly L) • 1 ∧ (¬ F.Nice inclusion t x→ a = 0)
public def Low (n:ℕ) (x y:r) (A:Block p d):Prop :=
  ∀ t,F.Nice σ (t + n) y →
    Clock.Filtered (addition p n) (F.resid σ x y A) ∧ (¬ F.Nice σ t x→ A = 0)
variable {F p σ} {m n:ℕ} {x y z:r} {A B:Block p d} {a b:ℂ}
namespace High
theorem zero:F.High p n x y 0 0:= by
  intro t _
  simp [resid_zero]
theorem add (h:F.High p n x y A a) (h':F.High p n x y B b) :
    F.High p n x y (A + B) (a + b):= by
  intro t hy
  rw [resid_add,(h t hy).1,(h' t hy).1,map_add,add_smul]
  exact ⟨rfl,fun hn => by rw [(h t hy).2 hn,(h' t hy).2 hn,add_zero]⟩
theorem smul (h:F.High p n x y A a) (c:ℂ) :
    F.High p n x y ((C c:Poly L) • A) (c * a):= by
  intro t hy
  rw [resid_smul,(h t hy).1,map_mul,mul_smul]
  exact ⟨rfl,fun hn => by rw [(h t hy).2 hn,mul_zero]⟩
theorem sum {ι:Type*} (s:Finset ι) {f:ι→ Block p d} {g:ι→ ℂ}
    (h:∀ i,F.High p n x y (f i) (g i)) :
    F.High p n x y (∑ i ∈ s,f i) (∑ i ∈ s,g i):= by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih
theorem mul (h:F.High p m x y A a) (h':F.High p n y z B b) :
    F.High p (m + n) x z (A * B) (a * b):= by
  intro t hz
  rw [← add_assoc] at hz
  obtain ⟨he',hb⟩:= h' _ hz
  rw [resid_mul _ _ _ y,he']
  by_cases hy:F.Nice inclusion (t + m) y
  · obtain ⟨he,ha⟩:= h t hy
    refine ⟨?_,fun hn => by rw [ha hn,zero_mul]⟩
    rw [he,smul_mul_assoc,one_mul,map_mul,mul_smul]
  · rw [hb hy]
    simp
end High
namespace Low
theorem zero:F.Low p σ n x y 0:= by
  intro t _
  rw [resid_zero]
  exact ⟨.zero,fun _ => rfl⟩
theorem add (h:F.Low p σ n x y A) (h':F.Low p σ n x y B) :
    F.Low p σ n x y (A + B):= by
  intro t hy
  rw [resid_add]
  exact ⟨(h t hy).1.add (h' t hy).1,
    fun hn => by rw [(h t hy).2 hn,(h' t hy).2 hn,add_zero]⟩
theorem smul (h:F.Low p σ n x y A) (c:Poly L) :
    F.Low p σ n x y (c • A):= by
  intro t hy
  rw [resid_smul]
  exact ⟨(h t hy).1.smul c,fun hn => by rw [(h t hy).2 hn,smul_zero]⟩
theorem sum {ι:Type*} (s:Finset ι) {f:ι→ Block p d}
    (h:∀ i,F.Low p σ n x y (f i)) :
    F.Low p σ n x y (∑ i ∈ s,f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)
theorem mul (h:F.Low p σ m x y A) (h':F.Low p σ n y z B) :
    F.Low p σ (m + n) x z (A * B):= by
  intro t hz
  rw [← add_assoc] at hz
  by_cases hy:F.Nice σ (t + m) y
  · rw [resid_mul _ _ _ y,addition_add]
    exact ⟨(h t hy).1.mul (h' _ hz).1,fun hn => by rw [(h t hy).2 hn,zero_mul]⟩
  · rw [(h' _ hz).2 hy,mul_zero,resid_zero]
    exact ⟨.zero,fun _ => rfl⟩
end Low
namespace Transit
theorem eq_one (h:F.Transit σ n x y A) {t:ℕ} (hy:F.Nice σ (t + n) y) :
    F.resid σ x y A = 1:= by
  rw [resid,mul_assoc,(h t hy).2,Clock.Gauge.back_g]
theorem high (h:F.Transit inclusion n x y A) :
    F.High p n x y A 1:= by
  intro t hy
  rw [map_one,one_smul]
  exact ⟨h.eq_one hy,fun hn => (hn (h t hy).1).elim⟩
theorem low (h:F.Transit σ n x y A) :
    F.Low p σ n x y A:= by
  intro t hy
  rw [h.eq_one hy]
  exact ⟨.one,fun hn => (hn (h t hy).1).elim⟩
theorem sandwich (h:F.Transit σ 1 x y A)
    {P Q:Block p d}
    (hP:Clock.Filtered (Loop.allowance p) P) (hQ:Clock.Filtered (Loop.allowance p) Q) :
    F.Low p σ 1 x y (P * A * Q):= by
  intro t hy
  refine ⟨?_,fun hn => (hn (h t hy).1).elim⟩
  rw [resid_mul _ _ _ y,resid_mul _ _ _ x,h.eq_one hy,mul_one,addition_one]
  exact ((F.G σ x).back_conj hP).mul ((F.G σ y).back_conj hQ)
end Transit
end Frames
public abbrev Index (p:Pace L) (d r:Type):= (aMask p d).Idx × r
variable [Fintype r] [DecidableEq r]
theorem target_apply (f:Equiv.Perm r) (x y:r) :
    permMatrixHom f x y = if x = f y then (1:ℂ) else 0:= by
  simp [Equiv.symm_apply_eq]
theorem target_norm (f:Equiv.Perm r) :
    ‖(permMatrixHom f:Matrix r r ℂ)‖ ≤ exp 0:= by
  have e:permMatrixHom f = (1:Matrix r r ℂ).submatrix id f :=
    Matrix.ext fun x y => by rw [target_apply,Matrix.submatrix_apply,Matrix.one_apply]; rfl
  rw [e,Real.exp_zero]
  exact (Matrix.opNorm_submatrix_le _ _ f.injective).trans Matrix.opNorm_one_le
namespace Frames
variable (F:Frames L d r) (p:Pace L)
public def Works (n:ℕ) (f:Equiv.Perm r):Prop :=
  ∃ (A:Matrix (Index p d r) (Index p d r) (ArithPoly L)),∃ H X,
    GateHeight (n * expense p) A ∧
    Precise (precision p) (n * expense p) (A.map (MvPolynomial.map inclusion)) H ∧
    Precise (faultPrecision p) (n * 2) (permMatrixHom f) X ∧
    (∀ x y,F.High p n x y (cut H x y) (X x y)) ∧
    ∀ σ,RootI.Good σ →
      ∃ D B,Precise (precision p) (n * expense p) (A.map (MvPolynomial.map σ)) D ∧
        Factors (n * thin L (Index p d r)) (D - B) ∧
        (∀ x y,F.Low p σ n x y (cut B x y))
variable {F p} {m n:ℕ} {f g:Equiv.Perm r}
theorem Works.mul (h:F.Works p m f) (h':F.Works p n g) :
    F.Works p (m + n) (f * g):= by
  obtain ⟨A,H,X,hA,hH,hX,hhigh,hlow⟩:= h
  obtain ⟨A',H',X',hA',hH',hX',hhigh',hlow'⟩:= h'
  unfold Works
  simp only [map_mul,Nat.cast_add,add_mul]
  refine ⟨A * A',H * H',X * X',hA.mul hA',?_,hX.mul hX',?_,?_⟩
  · rw [Matrix.map_mul]
    exact hH.mul hH'
  · intro x y
    rw [cut_mul,Matrix.mul_apply]
    exact High.sum _ (fun z => (hhigh x z).mul (hhigh' z y))
  · intro σ hσ
    obtain ⟨D,B,hD,hB,hl⟩:= hlow σ hσ
    obtain ⟨D',B',hD',hB',hl'⟩:= hlow' σ hσ
    rw [Matrix.map_mul]
    refine ⟨D * D',B * B',hD.mul hD',?_,?_⟩
    · rw [← sub_add_sub_cancel _ (B * D'),← sub_mul,← mul_sub]
      exact (hB.mul_right _).add (hB'.mul_left _)
    · intro x y
      rw [cut_mul]
      exact Low.sum _ (fun z => (hl x z).mul (hl' z y))
theorem works_of_exact
    (W:r→ Matrix (aMask p d).Idx (aMask p d).Idx (IntPoly L))
    (hb:∀ y,‖(W y).map (MvPolynomial.map (Int.castRingHom ℂ))‖ ≤ exp (n * expense p))
    (ht:∀ σ y,F.Transit σ n (f y) y ((W y).map (MvPolynomial.map (Int.castRingHom ℂ)))) :
    F.Works p n f:= by
  let w y:= (W y).map (MvPolynomial.map (Int.castRingHom qbar))
  let A:Matrix (Index p d r) (Index p d r) (ArithPoly L) :=
    (Matrix.blockDiagonal w).submatrix (Prod.map id f.symm) id
  have map_w (σ:Emb) (y:r) :
      (w y).map (MvPolynomial.map σ) = (W y).map (MvPolynomial.map (Int.castRingHom ℂ)) :=
    Matrix.ext fun i j => (MvPolynomial.map_map _ σ (W y i j)).trans
      (congrArg (fun t => MvPolynomial.map t (W y i j)) (Subsingleton.elim _ _))
  have hd:Den (n * expense p) 1 :=
    Den.one.mono (mul_nonneg (by positivity) (expense_nonneg p))
  have hA:Budget (n * expense p) 1 A:= by
    refine (Budget.blockDiagonal hd (fun y => ⟨hd,?_,?_⟩)).submatrix _ Function.injective_id
    · refine clears_one.mpr (fun i j => mem_ints.mpr fun e => ?_)
      change IsIntegral ℤ (MvPolynomial.coeff e
        (MvPolynomial.map (Int.castRingHom qbar) (W y i j)))
      rw [MvPolynomial.coeff_map_apply]
      exact isIntegral_intCast _
    · intro σ
      rw [map_w]
      exact hb y
  have he (σ:Emb) (x y:r) :
      cut (A.map (MvPolynomial.map σ)) x y =
        if x = f y then (W y).map (MvPolynomial.map (Int.castRingHom ℂ)) else 0:= by
    change (cut (Matrix.blockDiagonal w) (f.symm x) y).map (MvPolynomial.map σ) = _
    simp only [cut_blockDiagonal,Equiv.symm_apply_eq]
    split
    · subst x; rw [Equiv.symm_apply_apply,map_w]
    · exact Matrix.map_zero _ (map_zero _)
  refine ⟨A,_,permMatrixHom f,hA.height,.refl (hA.house _),
    (Precise.refl (target_norm f)).mono (by positivity),?_,?_⟩
  · intro x y
    rw [he,target_apply]
    split
    · subst x; exact (ht inclusion y).high
    · exact .zero
  · intro σ _
    refine ⟨A.map (MvPolynomial.map σ),A.map (MvPolynomial.map σ),.refl (hA.house _),?_,?_⟩
    · rw [sub_self]
      exact Factors.zero.mono (by unfold thin; positivity)
    · intro x y
      rw [he]
      split
      · subst x; exact (ht σ y).low
      · exact .zero
theorem works_of_trivial (h:∀ σ y,F.Transit (p:= p) σ n (f y) y 1) :
    F.Works p n f:= by
  refine works_of_exact (fun _ => 1) ?_ ?_
  · intro _
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.opNorm_one_le.trans (Real.one_le_exp
      (mul_nonneg (by positivity) (expense_nonneg p)))
  · intro σ y
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact h σ y
theorem Works.one:F.Works p 0 1 :=
  works_of_trivial (fun _ _ _ h => ⟨h,one_mul _⟩)
end Frames
namespace Frames
open Matrix
variable {K:Type} [Field K]
variable {A:Arm K d} {v:InfinitePlace K} {p:Pace L}
variable {V h:ℕ} {f:GL d (ZMod V) →* Equiv.Perm r}
variable {F:Frames L d (r × Buffer p)} {x y:r × Buffer p}
variable {N:Matrix (aMask p d).Idx (aMask p d).Idx ℂ}
private theorem vacuum (g:GL d ℤ) :
    Loop.action A v p g 0 0 = 1:= by
  simp [Loop.action,Clock.yLift,Clock.aff_apply,PolyAction.monoEval]
omit [Fintype r] [DecidableEq r] in
theorem high_loop (hN:N ∈ Loop.highSpace A v p f h x.1 y.1)
    (ht:∀ g,Loop.Allowed A h g→ x.1 = f (Loop.reduce V g) y.1 →
      F.Transit inclusion 1 x y ((Loop.action A v p g).map C)) :
    F.High p 1 x y (N.map C) (N 0 0):= by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨g,hg,hx,rfl⟩:= hN
    rw [vacuum]
    exact (ht g hg hx).high
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact .zero
  | add _ _ _ _ ih ih' =>
    rw [Matrix.map_add _ (map_add _)]
    exact ih.add ih'
  | smul c _ _ ih =>
    rw [Matrix.map_smul' _ _ _ (map_mul _)]
    exact ih.smul c
private theorem vacuum_target (g:GL d ℤ) :
    (Loop.target A v p f g).submatrix (0,·) (0,·) =
      permMatrixHom ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))):= by
  apply Matrix.ext
  intro x y
  rw [target_apply]
  by_cases he:x.2 = y.2 <;> simp [Loop.target,vacuum,Matrix.one_apply,Prod.ext_iff,he]
variable [NumberField K] [NeZero V] {i:RootI K}
omit [Fintype r] [DecidableEq r] in
theorem low_loop {σ:Emb} (hN:N ∈ Loop.lowSpace i A v p f h σ x.1 y.1)
    (ht:∀ g,Loop.Allowed A h g→ x.1 = f (Loop.step A v V σ g) y.1 →
      F.Transit σ 1 x y ((Loop.action A (i.move v σ) p g).map C)) :
    F.Low p σ 1 x y (N.map C):= by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨g,hg,hx,P,Q,hP,hQ,rfl⟩:= hN
    rw [Matrix.map_mul,Matrix.map_mul]
    exact (ht g hg hx).sandwich (hP.map _) (hQ.map _)
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact .zero
  | add _ _ _ _ ih ih' =>
    rw [Matrix.map_add _ (map_add _)]
    exact ih.add ih'
  | smul c _ _ ih =>
    rw [Matrix.map_smul' _ _ _ (map_mul _)]
    exact ih.smul _
variable {g:GL d ℤ} (a:Loop.Gate i A v p f g h)
private theorem fault :
    Precise (faultPrecision p) 2
      (permMatrixHom ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))))
      (a.model.submatrix (0,·) (0,·)):= by
  rw [← zero_add (2:ℝ)]
  refine Precise.of_error (by unfold faultPrecision; positivity) (target_norm _) ?_
  rw [← vacuum_target (A:= A) (v:= v),norm_sub_rev,zero_sub,faultPrecision,← neg_mul]
  exact (opNorm_submatrix_le (a.model - Loop.target A v p f g) _ (Prod.mk_right_injective _)).trans a.fault
private theorem spread (σ:Emb) :
    (a.mat.map C).map (MvPolynomial.map (σ:= Vars L) σ) =
      (a.mat.map σ).map C :=
  Matrix.ext fun _ _ => MvPolynomial.map_C ..
private theorem height:GateHeight (expense p) (a.mat.map (C (σ:= Vars L))):= by
  have:Loop.cost p ≤ expense p :=
    le_trans (le_add_of_nonneg_right (by norm_num:(0:ℝ) ≤ 2))
      (le_add_of_nonneg_right (light_nonneg _))
  obtain ⟨D,hd,he⟩:= a.clears
  refine GateHeight.mono ⟨D,hd,?_,?_⟩ this
  · intro x y
    rw [map_apply,← map_mul,C_mem_ints]
    exact he x y
  · intro σ
    rw [spread]
    exact (opNorm_map_le _ _ (fun _ => (MvPolynomial.norm_C _).le)).trans (a.house _)
private theorem precise {σ:Emb} {D} (he:‖a.mat.map σ - D‖ ≤ Loop.noise p) :
    Precise (precision p) (expense p)
      ((a.mat.map C).map (MvPolynomial.map (σ:= Vars L) σ)) (D.map C):= by
  rw [spread]
  refine ((Precise.of_error (precision_nonneg p) (a.house σ) ?_).mono
    (le_add_of_nonneg_right (light_nonneg p))).map _ (fun _ => (MvPolynomial.norm_C _).le)
  exact he.trans (Real.exp_le_exp.mpr (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (cost_nonneg p)))
include a in
theorem works_of_gate
    (high:∀ x y:r × Buffer p,∀ u,Loop.Allowed A h u →
      x.1 = f (Loop.reduce V u) y.1 →
      F.Transit inclusion 1 x y ((Loop.action A v p u).map C))
    (low:∀ σ,∀ x y:r × Buffer p,∀ u,Loop.Allowed A h u →
      x.1 = f (Loop.step A v V σ u) y.1 →
      F.Transit σ 1 x y ((Loop.action A (i.move v σ) p u).map C)) :
    F.Works p 1 ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))):= by
  unfold Works
  simp only [Nat.cast_one,one_mul]
  refine ⟨_,_,_,height a,precise a a.precise,fault a,?_,?_⟩
  · intro x y
    exact high_loop (a.high x y) (high x y)
  · intro σ hσ
    obtain ⟨P,B,hP,hB,he⟩:= a.low σ hσ
    refine ⟨_,P.map C,precise a he,?_,fun x y => low_loop (hP x y) (low σ x y)⟩
    rw [Matrix.map_add _ (map_add _),add_sub_cancel_left]
    exact hB.map C
end Frames
variable {K:Type} [Field K] [NumberField K]
variable {A:Arm K d} {v:InfinitePlace K}
open Filter
namespace Cmd
public def Ready (i:RootI K) (p:Pace L) (H:ℕ):Cmd A v→ Prop
  | .plain cmd => cmd.bound ≤ H
  | .loop g _ =>
    ∀ {V:ℕ} [NeZero V],2 ≤ V→ V ≤ Pace.K L (depth L) →
      ∀ {S:Type} [Fintype S] [DecidableEq S] (f:GL d (ZMod V) →* Equiv.Perm S),
        (∀ s,Function.Injective (fun z => f z s)) →
          Nonempty (Loop.Gate i A v p f g H)
variable {i:RootI K} (hl:A.Lifted Loop.GatePrimitives i)
include hl
theorem eventually_ready (cmd:Cmd A v) :
    ∃ c:ℕ,∀ᶠ L in atTop,∀ᶠ p in fast L,∀ H,2 ^ (c * R L) ≤ H→ cmd.Ready i p H:= by
  cases cmd with
  | plain cmd =>
    refine ⟨cmd.bound,?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    refine Eventually.of_forall fun p H hH => le_trans ?_ hH
    exact le_trans (Nat.le_mul_of_pos_right _ (by unfold R; positivity))
      (Nat.lt_two_pow_self.le)
  | loop g hg =>
    obtain ⟨c,hc⟩:= Loop.available_of_lifted hl hg
    refine ⟨c,?_⟩
    filter_upwards [hc] with L hL
    filter_upwards [hL] with p hp
    intro H hH V _ hv hv' S _ _ f hf
    exact (hp hv hv' f hf).map fun a => a.mono hH
theorem eventually_list_ready (l:List (Cmd A v)) :
    ∃ c:ℕ,∀ᶠ L in atTop,∀ᶠ p in fast L,∀ H,2 ^ (c * R L) ≤ H →
      ∀ cmd ∈ l,Ready i p H cmd:= by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons cmd l ih =>
    obtain ⟨c,hc⟩:= eventually_ready hl cmd
    obtain ⟨e,he⟩:= ih
    refine ⟨max c e,?_⟩
    filter_upwards [hc,he] with L hc he
    filter_upwards [hc,he] with p hc he
    intro H hH cmd' hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc H (le_trans (by gcongr <;> omega) hH)
    · exact he H (le_trans (by gcongr <;> omega) hH) _ hm
end Cmd
open Seed (Cells)
public abbrev Ambient (p:Pace L) (d:Type) [Fintype d] [DecidableEq d] (U V:ℕ) :=
  Sheet d (Cells L) U V × Buffer p
namespace Stage
variable {U V H:ℕ} [NeZero V]
variable (S:Stage A L U V H)
public def frames (p:Pace L):Frames L d (Ambient p d U V) where
  G σ x:= S.gauge σ x.1.1
  Nice σ n x:= S.Nice σ n x.1.1
variable {S} {p:Pace L}
theorem transit_of_traverses {σ:Emb} {x y:Ambient p d U V} {B:Block p d}
    (h:S.Traverses σ y.1.1 x.1.1 B) :
    (S.frames p).Transit σ 1 x y B :=
  fun t hy => h t hy
variable [NeZero U]
theorem works_swap (hv:2 ≤ V) (hv':V ≤ Pace.K L (depth L))
    (hb:S.SmallBound p)
    (hr:∀ cmd ∈ Cmd.program A S.v,Cmd.Ready S.i p H cmd) :
    (S.frames p).Works p (length A S.v) (swap S.T):= by
  refine induction_swap A S.v S.T _ .one (fun h h' => h.mul h') ?_ ?_
  · exact Frames.works_of_trivial (fun σ y =>
      transit_of_traverses (S.traverses_one σ y.1.1 _))
  intro cmd hcmd x hx
  have hc:= hr cmd hcmd
  cases cmd with
  | plain cmd =>
    refine Frames.works_of_exact (fun y => S.direct (cmd.step (x y.1.2)) _) ?_ ?_
    · intro y
      rw [Nat.cast_one,one_mul]
      exact (hb _ (cmd.small hc (hx _))).trans (Real.exp_le_exp.mpr (light_le_expense _))
    · intro σ y
      exact transit_of_traverses (S.traverses_simple σ y.1.1 _ cmd hc (hx y.1.2))
  | loop g hg =>
    obtain ⟨a⟩:= hc hv hv' (sheetAction (C:= Cells L) (U:= U)) sheetAction_free
    simp only [Cmd.step,controlled_loop]
    refine Frames.works_of_gate a ?_ ?_
    · intro s t u hu he
      apply transit_of_traverses
      rw [he]
      exact S.traverses_loop_high _ p hu
    · intro σ s t u hu he
      apply transit_of_traverses
      rw [he]
      exact S.traverses_loop σ _ p hu
end Stage
end OAT.CurvePeriods.Swap
end
end
end

-- CurvePeriods.Swap.Restriction
section
section
noncomputable section
namespace OAT.CurvePeriods.Swap
open Bridge NumberField Pace
open Real (exp)
open scoped Matrix Matrix.Norms.Operator OAT.MvPolynomialNorm
open Matrix hiding map
open Fintype (card)
open Arith
public def rarity (L:ℕ):ℕ:= ⌈exp (200 * R L)⌉₊
variable {L:ℕ}
public structure Allowance (p:Pace L) (w:ℕ):Prop where
  cost:w * expense p ≤ gateBudget p
  error:exp (w * expense p - precision p) ≤ gateError p
  fault:w * 2 - faultPrecision p ≤ -(M p:ℝ)
  filtration:addition p w ≤ added p
  thin:(w + 1) * exp (-200 * R L) * 2 ≤ exp (-100 * R L)
theorem factors_rare {ι κ S:Type} [Fintype κ] [Semiring S]
    {P:κ→ Prop} {D:Matrix ι κ S} (hr:Rare (rarity L) P)
    (hz:∀ i j,¬P j→ D i j = 0) :
    Factors (thin L κ) D:= by
  classical
  refine ⟨Subtype P,inferInstance,?_,D.submatrix id Subtype.val,
    (1:Matrix κ κ S).submatrix Subtype.val id,?_⟩
  · rw [Rare,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hr
    rw [thin,neg_mul,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
    have hb:_ ≤ (rarity L:ℝ):= Nat.le_ceil (exp (200 * R L))
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans (by exact_mod_cast hr)
  · ext i j
    rw [mul_apply]
    change ∑ k:Subtype P,D i k * (1:Matrix κ κ S) k j = D i j
    by_cases hj:P j
    · rw [Finset.sum_eq_single_of_mem (⟨j,hj⟩:Subtype P) (Finset.mem_univ _)]
      · simp
      · intro k _ hk
        rw [Matrix.one_apply_ne (show k.val ≠ j from fun e => hk (Subtype.ext e)),mul_zero]
    · rw [hz i j hj]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [Matrix.one_apply_ne (show k.val ≠ j from fun e => hj (e ▸ k.property)),mul_zero]
variable {d r:Type} [Fintype d] [DecidableEq d]
namespace Frames
variable [Fintype r]
variable {p:Pace L} {F:Frames L d r} {w:ℕ} {σ:Emb}
public abbrev Op (p:Pace L) (d r:Type) :=
  Matrix (Index p d r) (Index p d r) (Poly L)
theorem trim {B:Op p d r} (hB:∀ x y,F.Low p σ w x y (cut B x y))
    (hr:Rare (rarity L) (fun y => ¬F.Nice σ w y)) :
    ∃ B':Op p d r,
      (∀ x y,Clock.Filtered (addition p w) (F.resid σ x y (cut B' x y))) ∧
      Factors (thin L (Index p d r)) (B - B'):= by
  classical
  let B':Op p d r:= Matrix.of fun i j => if F.Nice σ w j.2 then B i j else 0
  refine ⟨B',fun x y => ?_,factors_rare (hr.snd _) ?_⟩
  · by_cases h:F.Nice σ w y
    · rw [show cut B' x y = cut B x y from Matrix.ext (by simp [B',h])]
      exact (hB x y 0 (by simpa)).1
    · rw [show cut B' x y = 0 from Matrix.ext (by simp [B',h]),resid_zero]
      exact .zero
  · intro i j hj
    simp [B',not_not.mp hj]
variable {t:Tiles}
public def expand (e:t.Slot p ↪ r):t.GateIdx p d ↪ Index p d r :=
  (Function.Embedding.refl _).prodMap e
variable {G:t.Pos→ StageGauge L d} {e:t.Slot p ↪ r}
omit [Fintype r] in
theorem gauged_eq (hg:∀ x,F.G σ (e x) = G (t.pos x))
    {B:Op p d r} {C:Op p d (t.Slot p)}
    (h:∀ x y,cut C x y = F.resid σ (e x) (e y) (cut B (e x) (e y))) :
    gauged t p G C = B.submatrix (expand e) (expand e):= by
  refine cut_ext (fun x y => ?_)
  rw [gauged,cut_mul_diag,cut_diag_mul,h,← hg,← hg,of_resid]
  rfl
omit [Fintype r] in
theorem ideal_eq (hg:∀ x,F.G inclusion (e x) = G (t.pos x))
    {B:Op p d r} {X:Matrix r r ℂ}
    (h:∀ x y,F.High p w x y (cut B x y) (X x y))
    (hn:∀ x,F.Nice inclusion w (e x)) :
    ideal t p G (X.submatrix e e) = B.submatrix (expand e) (expand e):= by
  refine gauged_eq hg fun x y => ?_
  rw [cut_kronecker]
  exact (h (e x) (e y) 0 (by simpa using hn y)).1.symm
theorem low_decompose (hg:∀ x,F.G σ (e x) = G (t.pos x))
    {D B:Op p d r}
    (hd:Factors (w * thin L (Index p d r)) (D - B))
    (hB:∀ x y,F.Low p σ w x y (cut B x y))
    (hr:Rare (rarity L) (fun y => ¬F.Nice σ w y))
    (ha:Allowance p w) (hdense:card r ≤ 2 * card (t.Slot p)) :
    ∃ C N:Op p d (t.Slot p),
      (∀ i j,Clock.Filtered (added p) (cut C i j)) ∧
      Factors (exp (-100 * R L) * card (t.GateIdx p d)) N ∧
      gauged t p G C + N = D.submatrix (expand e) (expand e):= by
  obtain ⟨B',hf,hb⟩:= trim hB hr
  let C:Op p d (t.Slot p):= Matrix.of fun x y =>
    F.resid σ (e x.2) (e y.2) (cut B' (e x.2) (e y.2)) x.1 y.1
  refine ⟨C,(D - B').submatrix (expand e) (expand e),
    fun x y => (hf (e x) (e y)).mono ha.filtration,?_,?_⟩
  · have hc:(card (Index p d r):ℝ) ≤ 2 * card (t.GateIdx p d):= by
      rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdense) (by positivity)
    rw [← sub_add_sub_cancel D B B']
    refine ((hd.add hb).submatrix ..).mono ?_
    rw [← add_one_mul,thin,← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha.thin (by positivity)
  · rw [gauged_eq hg (B:= B') (fun _ _ => by rfl),submatrix_sub,Pi.sub_apply,Pi.sub_apply,add_sub_cancel]
variable [DecidableEq r]
theorem fault_bound {f:Equiv.Perm r} (he:∀ x,f (e x) = e (t.swap p x))
    (ha:Allowance p w) {X:Matrix r r ℂ}
    (h:Precise (faultPrecision p) (w * 2) (permMatrixHom f) X) :
    ‖X.submatrix e e - t.swapMat p ℂ‖ ≤ exp (-(M p:ℝ)):= by
  have he':(permMatrixHom f).submatrix e e = t.swapMat p ℂ :=
    Matrix.ext fun x y => by
      simp only [submatrix_apply,target_apply,he,e.injective.eq_iff,Tiles.swapMat_apply]
  rw [← he']
  exact (h.submatrix e e.injective).symm.error.trans (Real.exp_le_exp.mpr ha.fault)
theorem win {n τ:Type} [Fintype n] {s:ℕ} {j:n ↪ Lane L}
    {views:Emb→ τ→ Prop} {hi:Matrix n n ℂ} {lo:τ→ Matrix n n ℂ}
    {f:Equiv.Perm r}
    (hw:F.Works p w f) (ha:Allowance p w)
    (hviews:∀ σ v,views σ v→ RootI.Good σ)
    (e:t.Slot p ↪ r) (he:∀ x,f (e x) = e (t.swap p x))
    (hdense:card r ≤ 2 * card (t.Slot p))
    (hn:∀ x,F.Nice inclusion w (e x))
    (hr:∀ σ,Rare (rarity L) (fun y => ¬F.Nice σ w y))
    (G:Emb→ t.Pos→ StageGauge L d)
    (hg:∀ σ x,F.G σ (e x) = G σ (t.pos x))
    (hb:∀ x,GaugeBound p (aMask p d) (G inclusion x) ∧
      GaugeBound p (cMask p d) (G inclusion x))
    (hm:∀ z:Jump L s n,∃ move:t.Start→ t.P,
      (∃ c:ℂ,∀ a,t.score (move a) = t.score (t.start a) + c) ∧
      (∀ a b,Displaces t p (G inclusion) (t.start a,b) (move a,b) j hi z) ∧
      ∀ σ v,views σ v→ ∀ a b,∃ z':Jump L (s + 1) n,
        Displaces t p (G σ) (t.start a,b) (move a,b) j (lo v) z') :
    ∃ E:Exchange t p d j s hi,E.Low views lo:= by
  choose move hs hhigh hlow using hm
  obtain ⟨A,H,X,hA,hH,hX,hcut,hat⟩:= hw
  let E:Exchange t p d j s hi:= {
    G:= G inclusion
    move:= move
    X:= X.submatrix e e
    gate:= A.submatrix (expand e) (expand e)
    boundsA x:= (hb x).1
    boundsC x:= (hb x).2
    score_move:= hs
    displaces:= hhigh
    fault:= fault_bound he ha hX
    height:= (hA.submatrix _ (expand e).injective).mono ha.cost
    high:= by
      rw [ideal_eq (hg _) hcut hn]
      exact (hH.submatrix (expand e) (expand e).injective).error.trans ha.error }
  refine ⟨E,fun σ v hv => ?_⟩
  obtain ⟨D,B,hD,hd,hB⟩:= hat σ (hviews σ v hv)
  obtain ⟨C,N,hf,hN,heq⟩:= low_decompose (hg σ) hd hB (hr σ) ha hdense
  refine ⟨G σ,C,N,fun z => hlow z σ v hv,hf,hN,?_⟩
  rw [heq]
  exact (hD.submatrix (expand e) (expand e).injective).error.trans ha.error
end Frames
theorem exists_marker (M:Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    ∃ f:M →ₗ[ℤ] ℂ,Function.Injective f:= by
  apply Module.Free.exists_linearMap_injective_of_rank_lt
  refine (Module.rank_lt_aleph0 _ _).trans
    (Cardinal.aleph0_lt_continuum.trans_le ?_)
  rw [← Complex.rank_rat_complex]
  exact Module.rank_top_le_rank_of_isScalarTower ..
variable {U:ℕ}
public structure Margin (U:ℕ) where
  size:ℕ
  room:size + size < U
namespace Margin
variable (b:Margin U) {D C:Type}
public def Inside (a:Payload D C U):Prop :=
  ∀ i c,(b.size:ℤ) ≤ payloadVal a i c ∧ payloadVal a i c + b.size < U
variable [NeZero U]
theorem val_cast (y:Matrix D C ℤ) (hy:∀ i c,0 ≤ y i c ∧ y i c < U) :
    payloadVal (y.map (Int.castRingHom (ZMod U))) = y :=
  Matrix.ext fun i c => (ZMod.val_intCast _).trans (Int.emod_eq_of_lt (hy i c).1 (hy i c).2)
theorem exists_inside:∃ a:Payload D C U,b.Inside a:= by
  let y:Matrix D C ℤ:= Matrix.of fun _ _ => b.size
  have hr:= b.room
  refine ⟨y.map (Int.castRingHom _),fun i c => ?_⟩
  rw [val_cast _ (by intro i c; simp [y]; omega)]
  simp [y]; omega
public def move (x:Matrix D C ℤ) (a:{z:Payload D C U // b.Inside z}):Payload D C U :=
  (payloadVal a.val - x).map (Int.castRingHom _)
theorem val_move {x:Matrix D C ℤ} (hx:∀ i c,(x i c).natAbs ≤ b.size)
    (a:Subtype b.Inside) :
    x + payloadVal (b.move x a) = payloadVal a.val:= by
  rw [move,val_cast,add_sub_cancel]
  intro i c
  have:= a.property i c
  specialize hx i c
  rw [Matrix.sub_apply]
  omega
theorem rare_boundary {A:ℕ} (h:A * 2 * b.size ≤ U) :
    Rare A (fun x:ZMod U =>
      ¬ ((b.size:ℤ) ≤ x.val ∧ (x.val:ℤ) + b.size < U)):= by
  cases U with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ u =>
    change Rare A (fun x:Fin (u + 1) =>
      ¬ ((b.size:ℤ) ≤ x.val ∧ (x.val:ℤ) + b.size < (u + 1:ℕ)))
    exact (Rare.fin_boundary h).mono fun x hx => by omega
theorem rare_outside [Fintype D] [Fintype C] {A:ℕ}
    (h:A * card D * card C * 2 * b.size ≤ U) :
    Rare A (fun a:Payload D C U => ¬b.Inside a):= by
  simp only [Inside,not_forall]
  refine Rare.exists fun i => Rare.exists fun c => ?_
  exact (((b.rare_boundary h).eval (Z:= fun _:C => ZMod U) (y:= c)).eval
    (Z:= fun _:D => C→ ZMod U) (y:= i)).equiv Matrix.of.symm
end Margin
theorem card_overhead {P:Type} [Finite P] (good:P→ Prop) {A:ℕ} {ε:ℝ}
    (h:Rare (A + 1) (fun x => ¬good x)) (he:0 ≤ ε) (ha:1 ≤ A * ε) :
    (Nat.card P:ℝ) ≤ Nat.card (Subtype good) * (1 + ε):= by
  classical
  let g:= Nat.card (Subtype good)
  let b:= Nat.card {x // ¬good x}
  have heq:Nat.card P = g + b :=
    (Nat.card_congr (Equiv.sumCompl good).symm).trans Nat.card_sum
  have h':A * b ≤ g:= by
    change (A + 1) * b ≤ Nat.card P at h
    rwa [add_one_mul,heq,add_le_add_iff_right] at h
  rw [heq,Nat.cast_add,mul_add,mul_one]
  have:(b:ℝ) ≤ g * ε :=
    calc
      _ ≤ (b:ℝ) * (A * ε):= le_mul_of_one_le_right (by positivity) ha
      _ = ((A:ℝ) * b) * ε:= by ring
      _ ≤ _:= mul_le_mul_of_nonneg_right (by exact_mod_cast h') he
  exact add_le_add le_rfl this
section
variable (D C:Type) [Fintype D] [Fintype C]
public def marker:Matrix D C ℤ →ₗ[ℤ] ℂ:= (exists_marker _).choose
theorem marker_injective:Function.Injective (marker D C) :=
  (exists_marker _).choose_spec
end
variable {V H:ℕ} [NeZero U] [NeZero V]
open Seed (Cells)
public def roomFactor (L:ℕ):ℕ:= (2 ^ (L ^ 2)) ^ 50
theorem roomFactor_mul:1 ≤ roomFactor L * lam L ^ 50:= by
  simp [roomFactor,lam,inv_pow]
public structure Fits (L:ℕ) (d:Type) [Fintype d]
    (b:Margin U) (V H:ℕ) (w:ℕ):Prop where
  min:2 ≤ V
  max:V ≤ K L (depth L)
  horizon:w < H
  rare:rarity L * m L ≤ H
  room:(roomFactor L + 1) * card (d ⊕ d) * m L * 2 * b.size ≤ U
  payload:U ^ (card (d ⊕ d) * m L) ≤ 2 ^ Pace.H L
  coarse:V ^ (card (d ⊕ d) * card (d ⊕ d)) * (V / U) ^ (card (d ⊕ d) * m L)
    ≤ 2 ^ (m L * L ^ 40)
open Position
namespace Atlas
variable {g:d→ ℕ}
variable (T:Atlas (tier g) (Cells L) U V H) (b:Margin U)
public def tiles:Tiles where
  P:= Carrier d (Cells L) U
  D:= T.Coarse
  Start:= {a:Carrier d (Cells L) U // b.Inside a}
  finStart:= Fintype.ofFinite _
  neStart:= ⟨b.exists_inside.choose,b.exists_inside.choose_spec⟩
  start:= Function.Embedding.subtype _
  score j:= marker _ _ (payloadVal j)
  inj:= fun _ _ he => Subtype.ext (by
    simpa only [map_payloadVal] using! congrArg (·.map (Int.castRingHom (ZMod U))) (marker_injective _ _ he))
theorem tiles_good {w:ℕ} (h:Fits L d b V H w) :
    (T.tiles b).Good L where
  payload:= by
    change card (Payload (d ⊕ d) (Cells L) U) ≤ _
    rw [card_payload,Fintype.card_fin]
    exact h.payload
  coarse:= T.coarse_le.trans (by rw [Fintype.card_fin]; exact h.coarse)
  full:= by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact card_overhead b.Inside (b.rare_outside (by rw [Fintype.card_fin]; exact h.room))
      (by unfold lam; positivity) roomFactor_mul
theorem score_move {x:Phase d (Cells L)} (hx:∀ i c,(x i c).natAbs ≤ b.size) :
    ∃ c:ℂ,∀ a:(T.tiles b).Start,
      (T.tiles b).score (b.move x a) = (T.tiles b).score ((T.tiles b).start a) + c:= by
  refine ⟨- marker _ _ x,fun a => ?_⟩
  change marker _ _ (payloadVal (b.move x a)) = marker _ _ (payloadVal a.val) + _
  rw [← b.val_move hx a,map_add]
  abel
public def locate (x:(T.tiles b).Pos):Label d (Cells L) V :=
  T.pack x.2 x.1
theorem locate_move {x:Phase d (Cells L)} (hx:∀ i c,(x i c).natAbs ≤ b.size)
    (a:(T.tiles b).Start) (c:(T.tiles b).D) :
    T.locate b ((T.tiles b).start a,c) =
      reduce V (shift x) * T.locate b (b.move x a,c) :=
  (T.move_pack c (b.val_move hx a)).symm
public def useSlot (p:Pace L):(T.tiles b).Slot p ↪ Ambient p d U V where
  toFun x:= ((T.pack x.2.1 x.1.1,x.2.2),x.1.2)
  inj':= by
    intro x y h
    obtain ⟨h₁,h₃⟩:= Prod.mk.inj h
    obtain ⟨he,h₂⟩:= Prod.mk.inj h₁
    obtain ⟨hc,hi⟩:= T.pack_injective he
    exact Prod.ext (Prod.ext hi h₃) (Prod.ext hc h₂)
theorem swap_useSlot {p:Pace L} (x:(T.tiles b).Slot p) :
    swap T (T.useSlot b p x) = T.useSlot b p ((T.tiles b).swap p x) :=
  swap_pack T _ _ _ _
theorem slot_dense (p:Pace L):card (Ambient p d U V) ≤ 2 * card ((T.tiles b).Slot p):= by
  simp only [Ambient,Sheet,Tiles.Slot,Tiles.Track,Tiles.Head,Fintype.card_prod]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ T.dense)).trans_eq ?_
  change 2 * (card (T.tiles b).D * card (T.tiles b).P) * card (T.tiles b).P * _ = _
  ring
end Atlas
namespace Stage
variable {K:Type} [Field K] [NumberField K] {A:Arm K d}
variable (S:Stage A L U V H) (b:Margin U)
variable {n τ:Type} [Fintype n] (s:ℕ) (j:n ↪ Lane L)
variable (views:Emb→ τ→ Prop) (hi:Matrix n n ℂ) (lo:τ→ Matrix n n ℂ)
public structure Jumps:Prop where
  good:∀ σ v,views σ v→ RootI.Good σ
  high:∀ z:Jump L s n,∃ x:Matrix d (Cells L) ℤ,
    (∀ i c,(x i c).natAbs ≤ b.size) ∧
    S.displacement inclusion x = vector j hi z
  low:∀ σ v,views σ v→ ∀ y:Matrix d (Cells L) ℤ,
    (∀ i c,(y i c).natAbs ≤ V) →
    ∃ z:Jump L (s + 1) n,S.displacement σ y = vector j (lo v) z
variable {S b s j views hi lo} {p:Pace L}
theorem exchange_exists
    (hj:S.Jumps b s j views hi lo)
    (hf:Fits L d b V H (length A S.v))
    (ha:Allowance p (length A S.v))
    (hb:S.Bounded p)
    (hsmall:S.SmallBound p)
    (hr:∀ cmd ∈ Cmd.program A S.v,Cmd.Ready S.i p H cmd) :
    ∃ E:Exchange (S.T.tiles b) p d j s hi,E.Low views lo:= by
  refine Frames.win (works_swap hf.min hf.max hsmall hr) ha hj.good
    (S.T.useSlot b p) (S.T.swap_useSlot b) (S.T.slot_dense b p)
    (fun _ => S.nice_inclusion_pack _ _ hf.horizon) ?_
    (fun σ x => S.gauge σ (S.T.locate b x)) (fun _ _ => rfl)
    (fun _ => hb _) ?_
  · intro σ
    have hr':= S.rare_not_nice σ (M:= rarity L) (by rw [Fintype.card_fin]; exact hf.rare)
    refine ((hr'.fst _).fst _).mono (fun y hy hn => hy ?_)
    exact nice_mono hf.horizon.le hn
  intro z
  obtain ⟨x,hx,he⟩:= hj.high z
  let phase:Phase d (Cells L):= fromRows x 0
  have hp:∀ i c,(phase i c).natAbs ≤ b.size:= by
    rintro (i | i) c
    · exact hx i c
    · simp [phase]
  refine ⟨b.move phase,S.T.score_move b hp,?_,?_⟩
  · intro a c
    rw [Displaces,← he]
    exact shift_high _ (S.T.locate_move b hp a c)
      (S.nice_inclusion_pack _ _ S.T.two_le)
      (fun i r => (hx i r).trans (by have:= b.room; omega))
  · intro σ v hv a c
    obtain ⟨y,hy,he'⟩:= S.shift_low σ (aMask p d) (z:= x)
      (S.T.locate_move b hp a c)
    obtain ⟨z',hz'⟩:= hj.low σ v hv y hy
    exact ⟨z',by rw [Displaces,← hz']; exact he'⟩
end Stage
open Filter Topology
private theorem eventually_expense (L:ℕ) :
    ∀ᶠ p in fast L,expense p ≤ 2 * Loop.cost p:= by
  filter_upwards [(light_little L).bound (div_pos (pow_pos (lam_pos L) 7)
    (by norm_num:(0:ℝ) < 3))] with p h
  rw [Real.norm_of_nonneg p.light_pos.le,Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  unfold expense Loop.cost
  linarith [p.light_ge_one]
theorem eventually_allowance (w:ℕ) :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,Allowance p w:= by
  have h₁:∀ᶠ L in atTop,w * 2 * lam L ≤ 1:= by
    have:Tendsto (fun L => w * 2 * lam L) atTop (𝓝 0):= by
      simpa using (tendsto_lam.const_mul ((w:ℝ) * 2))
    exact this.eventually_le_const zero_lt_one
  have h₂:∀ᶠ L in atTop,(m L:ℝ) ^ 30 + 1 ≤ (lam L)⁻¹ ^ 3:= by
    have:Tendsto (fun L => lam L * (m L:ℝ) ^ 30 + lam L) atTop (𝓝 0):= by
      simpa using (lam_small 30).add tendsto_lam
    filter_upwards [this.eventually_le_const zero_lt_one] with L h
    have hi:1 ≤ (lam L)⁻¹:= (one_le_inv₀ (lam_pos L)).mpr (lam_le_one L)
    refine le_trans ?_ (le_self_pow₀ hi (by decide))
    rwa [← one_div,le_div_iff₀' (lam_pos L),mul_add,mul_one]
  filter_upwards [h₁,h₂,tendsto_R.eventually_ge_atTop (w + 1)] with L hw hl hR
  filter_upwards [eventually_expense L,(tendsto_M L).eventually_ge_atTop w] with p he hm
  have hp:= (lam_pos L).le
  have bound (x:ℝ) (hx:0 ≤ x) :
      w * (2 * (lam L ^ 7 * x)) ≤ lam L ^ 6 * x:= by
    rw [show w * (2 * (lam L ^ 7 * x)) = (w * 2 * lam L) * (lam L ^ 6 * x) from by ring]
    exact mul_le_of_le_one_left (by positivity) hw
  have hc:w * expense p ≤ gateBudget p :=
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans (bound _ (by positivity))
  refine ⟨hc,?_,?_,?_,?_⟩
  · have hcn:w * expense p ≤ p.N:= hc.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (pow_le_one₀ hp (lam_le_one L)))
    rw [gateError,Real.exp_le_exp,precision]
    linarith only [hcn,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg p.N)]
  · rw [faultPrecision]; linarith [show (w:ℝ) ≤ M p from by exact_mod_cast hm]
  · intro i
    apply Nat.le_floor
    rw [addition,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Nat.cast_mul,Nat.cast_add,
      ← two_mul,Loop.allowance]
    calc
      _ ≤ w * (2 * (lam L ^ 7 * (p.D i:ℝ))):= by
        gcongr; exact Nat.floor_le (by positivity)
      _ ≤ _:= (bound _ (by positivity)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp (lam_le_one L) (by decide))
          (by positivity))
  · rw [mul_right_comm,← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith [show (w:ℝ) + 1 ≤ R L from by exact_mod_cast hR]
private theorem rarity_bound (L:ℕ) :
    rarity L ≤ (2 ^ R L) ^ 400:= by
  rw [rarity,Nat.ceil_le,← pow_mul,show R L * 400 = 2 * (200 * R L) by ring,pow_mul]
  push_cast
  rw [show 200 * (R L:ℝ) = ((200 * R L:ℕ):ℝ) * 1 by simp,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _
private theorem eventually_room (c:ℕ) :
    ∀ᶠ L in atTop,(roomFactor L + 1) * m L * c ≤ 2 ^ R L:= by
  filter_upwards [eventually_ge_atTop 100,tendsto_m.eventually_ge_atTop c]
    with L hL hc
  have hj:1 ≤ roomFactor L:= Nat.succ_le_of_lt (by unfold roomFactor; positivity)
  calc
    _ ≤ roomFactor L * 2 * m L * m L:= Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hc
    _ ≤ _:= by
      rw [roomFactor,m,← pow_mul,← pow_succ,← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have h:0 < L:= by omega
      refine le_trans ?_ (show L ^ 3 ≤ R L from Nat.pow_le_pow_right h (by decide))
      have:L ≤ L ^ 2:= Nat.le_self_pow (by decide) _
      rw [pow_succ _ 2]
      exact le_trans (by omega) (Nat.mul_le_mul_left _ hL)
private theorem eventually_K_bound :
    ∀ᶠ L in atTop,K L (depth L) ≤ 2 ^ m L:= by
  filter_upwards [Kbits_upper,eventually_ge_atTop 4] with L hk hL
  rw [K_eq]
  apply Nat.pow_le_pow_right (by decide)
  have h:0 < L:= by omega
  apply Nat.le_of_mul_le_mul_right _ (r_pos h)
  calc
    _ ≤ 4 * m L * L ^ 2:= hk _ le_rfl
    _ = m L * (4 * L ^ 2):= by ring
    _ ≤ m L * (L ^ 3 * L ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hL.trans (Nat.le_self_pow (by decide) _)))
    _ = m L * Pace.r L:= by rw [← pow_add]; rfl
private theorem eventually_space (a k:ℕ) :
    ∀ᶠ L in atTop,
      (2 ^ m L) ^ (k * m L) ≤ 2 ^ Pace.H L ∧
      (2 ^ m L) ^ (k * k) * ((2 ^ R L) ^ a) ^ (k * m L) ≤ 2 ^ (m L * L ^ 40):= by
  filter_upwards [eventually_ge_atTop (k * k + a * k),eventually_ge_atTop k,
    eventually_gt_atTop 0] with L hL hk h
  constructor
  · rw [← pow_mul,mul_comm k,← mul_assoc,← sq]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (hk.trans (Nat.le_self_pow (by decide) _)))
  · rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ m L * ((k * k + a * k) * R L):= by
        rw [add_mul,mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (R_pos h)))
          (by apply le_of_eq; ring)
      _ ≤ m L * (L * L ^ 20):= Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)
      _ ≤ _:= by rw [← pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide))
theorem eventually_fits (g:d→ ℕ) (c duty w:ℕ) :
    ∀ᶠ L in atTop,∀ s < depth L,
      ∃ (U V H:ℕ) (_:NeZero U) (_:NeZero V) (b:Margin U),
        Nonempty (Atlas (tier g) (Cells L) U V H) ∧ Fits L d b V H w ∧
        c * K L s ≤ b.size ∧ c * V ≤ K L (s + 1) ∧ 2 ^ (duty * R L) ≤ H:= by
  let k:= card (d ⊕ d)
  let e:= duty + 402
  let a:= AGL.Tiling.exponent k e
  have ht:Tendsto (fun L => (2:ℕ) ^ R L) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide:1 < (2:ℕ))).comp tendsto_R
  filter_upwards [eventually_ge_atTop (1 + 1 + a),eventually_room (k * 2 * c),
    ht.eventually_gt_atTop (c + c),ht.eventually_gt_atTop w,
    eventually_K_bound,eventually_space a k] with L hL hroom hc hw hK hs
  let B:= 2 ^ R L
  have hm:m L ≤ B:= Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
  have hB:2 ≤ B:= Nat.one_lt_two_pow (R_pos (by omega:0 < L)).ne'
  let H:= B ^ e
  intro s hstage
  let U:= B * K L s
  let V:= U * B ^ a
  have hp:0 < B:= by omega
  have hBU:B ≤ U:= Nat.le_mul_of_pos_right _ (K_pos ..)
  have hUV:U ≤ V:= Nat.le_mul_of_pos_right _ (pow_pos hp _)
  have hU:0 < U:= hp.trans_le hBU
  have:NeZero U:= ⟨hU.ne'⟩
  have:NeZero V:= ⟨(hU.trans_le hUV).ne'⟩
  have hV:B * V ≤ K L (s + 1):= by
    rw [K_succ,mul_comm L,pow_mul]
    calc
      _ = K L s * B ^ (1 + 1 + a):= by dsimp [V,U]; ring
      _ ≤ _:= Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hL)
  have hmax:V ≤ K L (depth L) :=
    (Nat.le_mul_of_pos_left V hp).trans (hV.trans (K_mono L hstage))
  let b:Margin U:= ⟨c * K L s,by
    rw [← add_mul]; exact Nat.mul_lt_mul_of_pos_right hc (K_pos ..)⟩
  have hsize:2 * card (Cells L) ≤ H:= by
    rw [Fintype.card_fin]
    refine (Nat.mul_le_mul hB hm).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right hp (by omega)
  have hduty:2 ^ (duty * R L) ≤ H:= by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  refine ⟨U,V,H,inferInstance,inferInstance,b,
    Atlas.exists_atlas _ _ hB hsize (dvd_refl V),?_,le_rfl,
    le_trans (Nat.mul_le_mul_right V (show c ≤ B by omega)) hV,hduty⟩
  refine {
    min:= hB.trans (hBU.trans hUV)
    max:= hmax
    horizon:= hw.trans_le (Nat.le_self_pow (by omega) _)
    rare:= ?_
    room:= ?_
    payload:= (Nat.pow_le_pow_left (hUV.trans (hmax.trans hK)) _).trans hs.1
    coarse:= ?_ }
  · refine (Nat.mul_le_mul (rarity_bound L) hm).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp (by omega)
  · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ hroom)
    dsimp [b,k]; ring
  · rw [show V / U = B ^ a from Nat.mul_div_cancel_left _ hU]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hmax.trans hK) _)).trans hs.2
variable {F n τ:Type} [Field F] [NumberField F] [Fintype n]
variable {i:RootI F} {A:Arm F d}
variable {views:Emb→ τ→ Prop} {hi:Matrix n n ℂ} {lo:τ→ Matrix n n ℂ}
theorem admitsSwap_of_jump (hl:A.Lifted Loop.GatePrimitives i)
    (v:InfinitePlace F) (c:ℕ)
    (hj:∀ {L s U V H:ℕ} [NeZero V] (b:Margin U)
        (T:Atlas (tier A.grade) (Cells L) U V H),
      c * K L s ≤ b.size→ c * V ≤ K L (s + 1) →
      ∀ j:n ↪ Lane L,∃ outer,
        Stage.Jumps (A:= A) ⟨i,v,T,outer⟩ b s j views hi lo) :
    AdmitsSwap d views hi lo:= by
  obtain ⟨duty,hduty⟩:= Cmd.eventually_list_ready hl (Cmd.program A v)
  filter_upwards [eventually_fits A.grade c duty (length A v),eventually_allowance (length A v),
    hduty] with L hfit ha hr
  intro s hs
  obtain ⟨U,V,H,_,_,b,⟨T⟩,hf,hhi,hlo,hH⟩:= hfit s hs
  refine ⟨T.tiles b,T.tiles_good b hf,eventually_all.mpr fun j => ?_⟩
  obtain ⟨outer,hjump⟩:= hj b T hhi hlo j
  let S:Stage A L U V H:= ⟨i,v,T,outer⟩
  filter_upwards [ha,hr,S.eventually_bounded,S.eventually_smallBound]
    with p ha hr hb hsmall
  exact Stage.exchange_exists (S:= S) hjump hf ha hb hsmall (hr H hH)
end OAT.CurvePeriods.Swap
end
end
end

-- CurvePeriods.Swap.Jump
section
noncomputable section
namespace OAT.CurvePeriods
namespace Swap
open Matrix NumberField Pace Arith Bridge
section
variable {a b τ:Type} [Fintype a] [Fintype b] [Fintype τ]
lemma int_mat (M:Matrix a b ℚ) :
    ∃ c:ℕ,0 < c ∧ ∃ B:Matrix a b ℤ,B.map (Int.castRingHom ℂ) = (c:ℂ) • M.map (algebraMap ℚ ℂ):= by
  refine ⟨M.den,Nat.pos_of_ne_zero M.den_ne_zero,M.num,?_⟩
  ext i j
  change (M.num i j:ℂ) = M.den * (M i j:ℂ)
  rw [mul_comm]
  exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr M.den_ne_zero)).mp (M.num_div_den i j)
lemma int_mats (M:τ→ Matrix a b ℚ) :
    ∃ c:ℕ,0 < c ∧ ∃ B:τ→ Matrix a b ℤ,
      ∀ t,(B t).map (Int.castRingHom ℂ) = (c:ℂ) • (M t).map (algebraMap ℚ ℂ):= by
  obtain ⟨c,hc,B,hB⟩:= int_mat (Matrix.of fun i (j:b × τ) => M j.2 i j.1)
  refine ⟨c,hc,fun t => Matrix.of fun i j => B i (j,t),?_⟩
  intro t
  ext i j
  exact congrArg (fun A => A i (j,t)) hB
omit [Fintype a] in
lemma column_bound (B:Matrix a b ℤ) {c:ℕ}
    (h:∀ i,∑ j,(B i j).natAbs ≤ c)
    {t:Type} {V:ℕ} (y:Matrix b t ℤ) (hy:∀ i j,(y i j).natAbs ≤ V)
    (i:a) (k:t) :
    ((B * y) i k).natAbs ≤ c * V:= by
  rw [mul_apply]
  refine (Int.natAbs_sum_le ..).trans (le_trans ?_ (Nat.mul_le_mul_right _ (h i)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hy ..)
end
open Seed (Cells)
open MvPolynomial (C X)
variable {n:Type} {L s:ℕ}
public def jumpMat (z:Jump L s n):Matrix n (Cells L) ℤ :=
  Matrix.of fun i c => (z c i).val
lemma jumpMat_bound (z:Jump L s n) (i:n) (c:Cells L) :
    (jumpMat z i c).natAbs ≤ K L s:= by
  have ⟨h₁,h₂⟩:= (z c i).property
  change (z c i).val.natAbs ≤ K L s
  omega
lemma exists_jump (B:Matrix n (Cells L) ℤ)
    (h:∀ i c,(B i c).natAbs ≤ K L s) :
    ∃ z:Jump L s n,jumpMat z = B :=
  ⟨fun c i => ⟨B i c,by have:= h i c; constructor <;> omega⟩,rfl⟩
public def outerVars (j:n ↪ Lane L):Matrix n (Samples L) (IntPoly L) :=
  Matrix.of fun i t => X (j i,t)
variable [Fintype n] {d:Type}
public def outer (j:n ↪ Lane L) (P:Matrix n d ℤ) :
    Matrix d (Samples L) (IntPoly L) :=
  (P.map C)ᵀ * outerVars j
public def overC (L:ℕ):IntPoly L →+* Poly L :=
  MvPolynomial.map (Int.castRingHom ℂ)
lemma overC_outer (j:n ↪ Lane L) (P:Matrix n d ℤ) :
    (outer j P).map (overC L) = ((P.map (Int.castRingHom ℂ)).map C)ᵀ * (outerVars j).map (overC L):= by
  erw [outer,Matrix.map_mul,transpose_map]
  congr 2
  ext
  simp [overC]
variable {F:Type} [Field F] [NumberField F]
variable [Fintype d] [DecidableEq d] {A:Arm F d}
private lemma move_shift {m r:Type} [Fintype m] [Fintype r]
    (P:Matrix n m ℂ) (A:Matrix m m ℂ) (X:Matrix m r ℂ)
    (T:Matrix n n ℂ) (Z:Matrix n r ℂ) (B:Matrix n (Samples L) (Poly L))
    (h:P * A * X = Tᵀ * Z) :
    ((A * X).map (C:ℂ →+* Poly L))ᵀ * ((P.map (C:ℂ →+* Poly L))ᵀ * B) =
      (Z.map (C:ℂ →+* Poly L))ᵀ * (T.map (C:ℂ →+* Poly L) * B):= by
  rw [← Matrix.mul_assoc,← transpose_mul,← Matrix.map_mul,← Matrix.mul_assoc,
    h,Matrix.map_mul,transpose_mul,transpose_map,transpose_transpose,Matrix.mul_assoc]
lemma displacement_vector {U V H:ℕ} [NeZero V]
    (S:Stage A L U V H) (σ:Emb) (x:Matrix d (Cells L) ℤ)
    (j:n ↪ Lane L) (P:Matrix n d ℤ) (T:Matrix n n ℂ) (z:Jump L s n)
    (ho:S.outer = outer j P)
    (h:P.map (Int.castRingHom ℂ) * A.cmp.mat (S.place σ) * x.map (Int.castRingHom ℂ) = Tᵀ * (jumpMat z).map (Int.castRingHom ℂ)) :
    S.displacement σ x = vector j T z:= by
  have hη:S.η = ((P.map (Int.castRingHom ℂ)).map C)ᵀ * (outerVars j).map (overC L):= by
    rw [Stage.η,ho]
    exact overC_outer j P
  funext i
  rcases i with ⟨c|k,t⟩
  · rw [vector,Stage.displacement]
    simp only [fromRows_apply_inl]
    rw [hη]
    refine (congrArg (fun M:Matrix (Cells L) (Samples L) (Poly L) => M c t)
      (move_shift _ _ _ _ _ ((outerVars j).map (overC L)) h)).trans ?_
    simp [mul_apply,outerVars,overC,jumpMat]
  · rfl
variable {i:RootI F}
lemma via_integral (hl:A.Lifted Loop.GatePrimitives i)
    (v:InfinitePlace F)
    {τ:Type} [Finite τ] {views:Emb→ τ→ Prop}
    {hi:Matrix n n ℂ} {lo:τ→ Matrix n n ℂ}
    (good:∀ σ t,views σ t→ RootI.Good σ)
    (P:Matrix n d ℤ)
    (B:Matrix d n ℤ)
    (Z:τ→ Matrix n d ℤ)
    (hB:P.map (Int.castRingHom ℂ) * A.cmp.mat v * B.map (Int.castRingHom ℂ) = hiᵀ)
    (hZ:∀ σ t,views σ t →
      P.map (Int.castRingHom ℂ) * A.cmp.mat (i.move v σ) = (lo t)ᵀ * (Z t).map (Int.castRingHom ℂ)) :
    AdmitsSwap d views hi lo:= by
  obtain ⟨c,hc⟩:= Finite.exists_le fun i => ∑ j,(B i j).natAbs
  obtain ⟨e,he⟩:= Finite.exists_le fun x:τ × n => ∑ j,(Z x.1 x.2 j).natAbs
  apply admitsSwap_of_jump hl v (max c e)
  intro L s U V H _ b T hu hv j
  refine ⟨outer j P,good,?_,?_⟩
  · intro z
    refine ⟨B * jumpMat z,?_,displacement_vector _ _ _ _ P _ _ rfl ?_⟩
    · intro i k
      exact (column_bound B (c:= max c e) (fun i => le_max_of_le_left (hc i))
        _ (jumpMat_bound z) i k).trans hu
    · rw [Stage.place_inclusion,Matrix.map_mul,← Matrix.mul_assoc,hB]
  · intro σ t ht y hy
    obtain ⟨z,hz⟩:= exists_jump (Z t * y) (fun i k =>
      (column_bound (Z t) (c:= max c e) (fun i => le_max_of_le_right (he (t,i)))
        _ hy i k).trans hv)
    refine ⟨z,displacement_vector _ _ _ _ P _ _ rfl ?_⟩
    rw [hz,Matrix.map_mul,← Matrix.mul_assoc,← hZ σ t ht]; rfl
variable [DecidableEq n] {cmp:Comparison F n} {S:Marks F}
lemma projected (hl:A.Lifted Loop.GatePrimitives i)
    (p:Projection A.cmp cmp) (D:KeyData i cmp S) :
    ∃ h l:ℕ,0 < h ∧ 0 < l ∧
      AdmitsSwap d D.views (D.High h) (D.Low l):= by
  obtain ⟨a,ha,P,hP⟩:= int_mat p.mat
  obtain ⟨Q,hQ⟩:= p.exists_rightInverse
  obtain ⟨b,hb,B,hB⟩:= int_mat (Q * (D.r D.tilt)ᵀ)
  obtain ⟨l,hl₀,Z,hZ⟩:= int_mats fun t:S =>
    ((D.r t)ᵀ)⁻¹ * P.map (Int.castRingHom ℚ)
  refine ⟨a * b,l,Nat.mul_pos ha hb,hl₀,
    via_integral hl D.star (fun _ _ h => h.1) P B (fun t => Z t.2) ?_ ?_⟩
  · rw [hP,hB,Matrix.smul_mul,p.intertwine,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc,← Matrix.map_mul,← Matrix.mul_assoc p.mat,hQ,Matrix.one_mul,
      transpose_map,smul_smul,KeyData.High,Betti.chart,transpose_smul,transpose_mul,
      transpose_transpose,Nat.cast_mul]
  · intro σ t ht
    have hl':(l:ℂ) ≠ 0:= by exact_mod_cast hl₀.ne'
    have hm:(P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = P.map (Int.castRingHom ℂ):= by
      ext
      exact map_intCast (algebraMap ℚ ℂ) _
    have hu:IsUnit (D.r t.2)ᵀ:= by rw [isUnit_transpose]; exact D.unit t.2
    rw [← ht.2,KeyData.Low,Betti.chart,transpose_smul,transpose_mul,transpose_transpose,
      Matrix.smul_mul,hZ,Matrix.mul_smul,inv_smul_smul₀ hl',Matrix.mul_assoc,
      ← transpose_map,← Matrix.map_mul,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu),Matrix.one_mul,
      hm,hP,Matrix.smul_mul,p.intertwine,Matrix.mul_smul]
end Swap
theorem GateKeyFromArm.assemblyStep (bridge:Bridge.KeyFromSwap) :
    GateKeyFromArm:= by
  intro F _ _ i d _ _ A hl n _ _ cmp p S D
  obtain ⟨h,l,hh,hl,swap⟩:= Swap.projected hl p D
  exact bridge D hh hl swap
end OAT.CurvePeriods
end
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
  exact @OAT.CurvePeriods.GateKeyFromArm.assemblyStep
