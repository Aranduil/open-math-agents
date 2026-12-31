import OMAStatements.S_mo_513823
import Mathlib

/-!
# A finite counterexample to MathOverflow 513823

An element is a nonempty set of labels together with a quadratic polynomial
for each design window covering those labels. At a singleton label, each
polynomial must vanish at that label. The product unions the labels and
averages the polynomials on the surviving windows.

The 21 singleton blocks dominate the cardinality. A pair of rows with
different labels can match very few of their columns. For two distinct rows
with equal labels, one window distinguishes at least 11 of the 21 singleton
blocks, up to exceptional hyperplane sections.
-/

namespace Counter
abbrev K := Fin 21

/-- The 21 cyclic translates of a 13-point difference covering. -/
def pattern (d : Fin 21) : Bool :=
  [1, 2, 3, 5, 6, 7, 8, 12, 14, 16, 17, 19, 20].contains d.val

def incident (h i : K) : Bool := pattern (i - h)

def window (h : K) : Finset K := Finset.univ.filter fun i => incident h i

def windowsAt (i : K) : Finset K := Finset.univ.filter fun h => incident h i

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem design_check :
    (∀ h, (window h).card = 13) ∧ (∀ i, (windowsAt i).card = 13) ∧
    (∀ i j : K, i ≠ j → ((windowsAt i) ∩ (windowsAt j)).card ≤ 8) := by
  decide

abbrev V (F : Type*) := F × F × F

section
variable {F : Type*} [Field F]

def ev (t : F) (v : V F) : F :=
  v.1 + t * v.2.1 + t^2 * v.2.2

def plane (t : F) := {v : V F // ev t v = 0}

def planeEquiv (t : F) : plane t ≃ F × F where
  toFun v := v.val.2
  invFun w := ⟨⟨-(t*w.1 + t^2*w.2), w⟩, by simp [ev]⟩
  left_inv v := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change -(t*v.val.2.1 + t^2*v.val.2.2) = v.val.1
    have h := v.property
    dsimp [ev] at h
    linear_combination -h
  right_inv _ := rfl

noncomputable instance planeFintype [Fintype F] (t : F) : Fintype (plane t) :=
  Fintype.ofEquiv (F × F) (planeEquiv t).symm

@[simp] theorem card_plane [Fintype F] (t : F) :
    Fintype.card (plane t) = (Fintype.card F)^2 := by
  rw [Fintype.card_congr (planeEquiv t), Fintype.card_prod, pow_two]

private theorem slope {x y : F} {a b : V F}
    (ne : x ≠ y) (hx : ev x a = ev x b) (hy : ev y a = ev y b) :
    a.2.1-b.2.1+(x+y)*(a.2.2-b.2.2) = 0 := by
  have h : (x-y) * (a.2.1-b.2.1+(x+y)*(a.2.2-b.2.2)) = 0 := by
    dsimp [ev] at hx hy
    linear_combination hx - hy
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)

private theorem ext_of_two_and_top {x y : F} {a b : V F}
    (ne : x ≠ y) (hx : ev x a = ev x b) (hy : ev y a = ev y b)
    (h2 : a.2.2 = b.2.2) : a = b := by
  have hs := slope ne hx hy
  rw [h2, sub_self, mul_zero, add_zero, sub_eq_zero] at hs
  apply Prod.ext _ (Prod.ext hs h2)
  dsimp [ev] at hx
  rw [hs, h2] at hx
  exact add_right_cancel (add_right_cancel hx)

theorem card_equal_eval_le_two {K : Type*} (s : Finset K) (label : K → F)
    (inj : Function.Injective label) (a b : V F) (ne : a ≠ b) [DecidableEq F] :
    (s.filter (fun i => ev (label i) a = ev (label i) b)).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp h
  replace hi := (Finset.mem_filter.mp hi).2
  replace hj := (Finset.mem_filter.mp hj).2
  replace hk := (Finset.mem_filter.mp hk).2
  have h1 := slope (inj.ne hij) hi hj
  have h2 := slope (inj.ne hik) hi hk
  have h3 : (label j - label k) * (a.2.2 - b.2.2) = 0 := by
    linear_combination h1 - h2
  have htop := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (inj.ne hjk)))
  exact ne (ext_of_two_and_top (inj.ne hij) hi hj htop)

open scoped Classical in
theorem card_section_le {I : Type*} [Fintype I] [Fintype F]
    {i j : F} (ne : i ≠ j) (h : I) (c : F) :
    Fintype.card {x : I → plane i // ev j (x h).val = c} ≤
      (Fintype.card F) ^ (2 * (Fintype.card I - 1) + 1) := by
  classical
  let T := {x : I → plane i // ev j (x h).val = c}
  let fn (x : T) : F × ({h' : I // h' ≠ h} → plane i) :=
    ⟨(x.val h).val.2.2, fun z => x.val z.val⟩
  have hinj : Function.Injective fn := by
    intro x y hxy
    apply Subtype.ext
    funext z
    by_cases hz : z = h
    · subst z
      apply Subtype.ext
      exact ext_of_two_and_top ne ((x.val h).property.trans (y.val h).property.symm)
        (x.property.trans y.property.symm) (congrArg Prod.fst hxy)
    · exact congrFun (congrArg Prod.snd hxy) ⟨z, hz⟩
  have hb := Fintype.card_le_of_injective fn hinj
  have cc : Fintype.card {h' : I // h' ≠ h} = Fintype.card I - 1 := by
    simp
  rw [Fintype.card_prod, Fintype.card_fun, cc, card_plane, ← pow_mul, Nat.mul_comm] at hb
  simpa only [T, Nat.pow_succ] using hb

end
open Finset
noncomputable section
open scoped Classical

abbrev I := {s : Finset K // s.Nonempty}
def oneTag (i : K) : I := ⟨{i}, Finset.singleton_nonempty _⟩
abbrev Active (s : I) := {h : K // s.val ⊆ window h}

variable (p : ℕ) [Fact p.Prime]
abbrev F := ZMod p
def label (i : K) : F p := (i.val : ZMod p)
def Local (s : I) := {v : V (F p) // ∀ j : K, s.val = {j} → ev (label p j) v = 0}
abbrev Block (s : I) := Active s → Local p s
abbrev S := (s : I) × Block p s

instance (s : I) : Fintype (Active s) := by unfold Active; infer_instance
instance (s : I) : Fintype (Local p s) := by unfold Local; infer_instance

def tag (x : S p) : Finset K := x.1.val
def rd (x : S p) (h : K) : V (F p) :=
  if ht : tag p x ⊆ window h then (x.2 ⟨h, ht⟩).val else 0

theorem ext_values {x y : S p} (ht : tag p x = tag p y)
    (hv : ∀ h, tag p x ⊆ window h → rd p x h = rd p y h) : x = y := by
  rcases x with ⟨s,x⟩
  rcases y with ⟨t,y⟩
  have he : s = t := Subtype.ext ht
  subst t
  congr 1
  funext h
  rcases h with ⟨h,hh⟩
  exact Subtype.ext (by simpa [rd, tag, hh] using hv h hh)

def half (x y : V (F p)) : V (F p) :=
  ((x.1 + y.1) / 2, (x.2.1 + y.2.1) / 2, (x.2.2 + y.2.2) / 2)

theorem eval_half (t : F p) (x y : V (F p)) :
    ev t (half p x y) = (ev t x + ev t y) / 2 := by
  unfold ev half
  dsimp
  ring

theorem half_dist (hp : (2 : F p) ≠ 0) (x y z : V (F p)) :
    half p (half p x y) z = half p (half p x z) (half p y z) := by
  apply Prod.ext
  · dsimp [half]; field_simp; ring
  · apply Prod.ext <;> dsimp [half] <;> field_simp <;> ring

def unionTag (s t : I) : I := ⟨s.val ∪ t.val, s.property.mono Finset.subset_union_left⟩

def joinOp (x y : S p) : S p :=
  ⟨unionTag x.1 y.1, fun h => ⟨half p (rd p x h.val) (rd p y h.val), by
    intro j hj
    have hx : x.1.val = {j} :=
      Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨x.1.property, fun a ha => Finset.mem_singleton.mp (hj ▸ Finset.mem_union_left _ ha)⟩
    have hy : y.1.val = {j} :=
      Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨y.1.property, fun a ha => Finset.mem_singleton.mp (hj ▸ Finset.mem_union_right _ ha)⟩
    have hax : tag p x ⊆ window h.val := Finset.subset_union_left.trans h.property
    have hay : tag p y ⊆ window h.val := Finset.subset_union_right.trans h.property
    rw [eval_half]
    simp only [rd, dif_pos hax, dif_pos hay]
    rw [(x.2 _).property j hx, (y.2 _).property j hy]
    simp⟩⟩

@[simp] theorem tag_join (x y : S p) :
    tag p (joinOp p x y) = tag p x ∪ tag p y := rfl

theorem rd_join (x y : S p) (h : K) (hx : tag p x ⊆ window h)
    (hy : tag p y ⊆ window h) :
    rd p (joinOp p x y) h = half p (rd p x h) (rd p y h) := by
  rw [rd, dif_pos (show tag p (joinOp p x y) ⊆ window h from Finset.union_subset hx hy)]
  rfl

theorem comm_join (x y : S p) : joinOp p x y = joinOp p y x := by
  apply ext_values
  · simp [Finset.union_comm]
  intro h hh
  obtain ⟨hx,hy⟩ := Finset.union_subset_iff.mp hh
  rw [rd_join _ _ _ _ hx hy, rd_join _ _ _ _ hy hx]
  simp [half, add_comm]

theorem dist_join (hp : (2 : F p) ≠ 0) (x y z : S p) :
    joinOp p (joinOp p x y) z = joinOp p (joinOp p x z) (joinOp p y z) := by
  apply ext_values
  · simp only [tag_join]; ext i; simp; tauto
  intro h hh
  obtain ⟨hxy,hz⟩ := Finset.union_subset_iff.mp hh
  obtain ⟨hx,hy⟩ := Finset.union_subset_iff.mp hxy
  rw [rd_join _ _ _ _ hxy hz, rd_join _ _ _ _ hx hy,
      rd_join p (joinOp p x z) (joinOp p y z) h (Finset.union_subset hx hz) (Finset.union_subset hy hz),
      rd_join _ _ _ _ hx hz, rd_join _ _ _ _ hy hz]
  exact half_dist p hp _ _ _

theorem label_inj (hp : 21 ≤ p) : Function.Injective (label p) := by
  intro i j h
  apply Fin.ext
  have hi : i.val < p := lt_of_lt_of_le i.isLt hp
  have hj : j.val < p := lt_of_lt_of_le j.isLt hp
  simpa [label, ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val h
def singleEquiv (i : K) : Local p (oneTag i) ≃ plane (label p i) where
  toFun x := ⟨x.val, x.property i rfl⟩
  invFun x := ⟨x.val, by
    intro j h
    have he : i = j := Finset.singleton_inj.mp h
    subst j
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def singleFn (i : K) : Block p (oneTag i) ≃ (Active (oneTag i) → plane (label p i)) :=
  Equiv.arrowCongr (Equiv.refl _) (singleEquiv p i)

theorem active_single (i : K) : Fintype.card (Active (oneTag i)) = 13 := by
  have eqs : (Finset.univ.filter fun h : K => (oneTag i).val ⊆ window h) = windowsAt i := by
    ext h
    simp [oneTag, window, windowsAt]
  change Fintype.card {h : K // (oneTag i).val ⊆ window h} = 13
  rw [Fintype.card_subtype, eqs]
  exact design_check.2.1 i

theorem active_le {s : I} {i j : K} (hi : i ∈ s.val) (hj : j ∈ s.val) (hne : i ≠ j) :
    Fintype.card (Active s) ≤ 8 := by
  change Fintype.card {h : K // s.val ⊆ window h} ≤ 8
  rw [Fintype.card_subtype]
  apply le_trans (Finset.card_le_card (t := windowsAt i ∩ windowsAt j) ?_) (design_check.2.2 i j hne)
  intro h hh
  have hs := (Finset.mem_filter.mp hh).2
  simpa [windowsAt, window] using And.intro (hs hi) (hs hj)

theorem block_size (i : K) : Fintype.card (Block p (oneTag i)) = p^26 := by
  rw [Fintype.card_congr (singleFn p i), Fintype.card_fun, card_plane,
    ZMod.card, active_single, ← pow_mul]

theorem block_bound {s : I} (h : ∀ j, s ≠ oneTag j) :
    Fintype.card (Block p s) ≤ p^24 := by
  obtain ⟨i,hi⟩ := s.property
  obtain ⟨j,hj,hne⟩ : ∃ j ∈ s.val, j ≠ i := by
    by_contra! hc
    exact h i (Subtype.ext (Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,hc⟩))
  have hc : Fintype.card (Local p s) ≤ p^3 := by
    calc
      _ ≤ Fintype.card (V (F p)) := Fintype.card_le_of_injective _ Subtype.val_injective
      _ = _ := by simp [V, pow_succ, Nat.mul_assoc]
  rw [Fintype.card_fun]
  calc
    _ ≤ (p^3)^(Fintype.card (Active s)) := Nat.pow_le_pow_left hc _
    _ ≤ (p^3)^8 := Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos _) (active_le hi hj hne.symm)
    _ = _ := by rw [← pow_mul]

-- A single budget covers the small blocks and exceptional sections.
-- Using a large prime lets us charge the same error to every tag.
theorem lower : 21*p^26 ≤ Fintype.card (S p) := by
  have hi : Function.Injective oneTag := by
    intro i j h
    exact singleton_inj.mp (congrArg Subtype.val h)
  rw [Fintype.card_sigma]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (univ.image oneTag)))
  rw [sum_image hi.injOn]
  simp only [block_size]
  simp [K]

def single (i : K) (u : Block p (oneTag i)) : S p := ⟨oneTag i,u⟩

theorem budget (P : S p → Prop) (J : Finset K)
    (hP : ∀ i ∉ J, #{u | P (single p i u)} ≤ 21*p^25) :
    #{x | P x} ≤ #J * p^26 + 2^21*(21*p^25) := by
  rw [card_filter,Fintype.sum_sigma]
  apply le_trans (b := ∑ s : I, ((if s ∈ J.image oneTag then p^26 else 0) + 21*p^25))
  · apply sum_le_sum
    intro s _
    rw [← card_filter]
    by_cases hs : ∃ i, s = oneTag i
    · obtain ⟨i,rfl⟩ := hs
      by_cases hi : i ∈ J
      · rw [if_pos (mem_image_of_mem _ hi)]
        exact (card_filter_le ..).trans (by rw [card_univ,block_size];omega)
      exact (hP i hi).trans (Nat.le_add_left _ _)
    apply le_trans (card_filter_le ..)
    rw [card_univ]
    have t := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by decide : 24 ≤ 25)
    have := block_bound p (not_exists.mp hs)
    omega
  have h : Fintype.card I ≤ 2^21 := by
    simpa [K] using (Fintype.card_le_of_injective (Subtype.val : I → Finset K) Subtype.val_injective)
  rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ card_image_le) (Nat.mul_le_mul_right _ h)

def Fits (a b x : S p) : Prop :=
  ∃ (j : K) (v : Block p (oneTag j)), joinOp p a x = joinOp p b (single p j v)

def extra (y : S p) := ¬∃ (j : K) (v : Block p (oneTag j)), y = single p j v

theorem matchBound {k : ℕ} (a b : S p) (X Y : Fin k → S p)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (he : ∀ l, joinOp p a (X l) = joinOp p b (Y l))
    (J : Finset K) (hj : #J ≤ 10)
    (hb : ∀ i ∉ J, #{u | Fits p a b (single p i u)} ≤ 21*p^25) :
    k ≤ 10*p^26 + 2*(2^21*(21*p^25)) := by
  let g (l : Fin k) := Fits p a b (X l)
  have h₁ : #(univ.filter g) ≤ #{x | Fits p a b x} :=
    card_le_card_of_injOn X (by simp [Set.MapsTo,g]) hx.injOn
  have h₂ : #{l | ¬g l} ≤ #{y | extra p y} := by
    apply card_le_card_of_injOn Y _ hy.injOn
    intro l hl
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨j,v,h⟩
    exact (mem_filter.mp hl).2 ⟨j,v,by rw [he,h]⟩
  have t := budget p (extra p) ∅ (by
    intro i _
    have h (v) : ¬ extra p (single p i v) := fun e => e ⟨i,v,rfl⟩
    simp [h])
  have t' := (budget p _ J hb).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _)
  have hk := card_filter_add_card_filter_not (s := univ) g
  rw [card_univ,Fintype.card_fin] at hk
  simp only [card_empty,zero_mul,zero_add] at t
  rw [two_mul,← add_assoc]
  exact hk.symm.le.trans (Nat.add_le_add (h₁.trans t') (h₂.trans t))

theorem same (hp : 21 ≤ p) (h2 : (2 : F p) ≠ 0) (a b : S p)
    (ht : tag p a = tag p b) (hne : a ≠ b) :
    ∃ J : Finset K, #J ≤ 10 ∧ ∀ i ∉ J, #{u | Fits p a b (single p i u)} ≤ 21*p^25 := by
  obtain ⟨h,ha,hd⟩ : ∃ h, tag p a ⊆ window h ∧ rd p a h ≠ rd p b h := by
    by_contra! e
    exact hne (ext_values p ht e)
  have hb : tag p b ⊆ window h := ht ▸ ha
  let c (j : K) := ev (label p j) (rd p b h) - ev (label p j) (rd p a h)
  let eqs := (window h).filter (fun i => ev (label p i) (rd p a h) = ev (label p i) (rd p b h))
  refine ⟨(window h)ᶜ ∪ eqs, ?_, ?_⟩
  · have t : #eqs ≤ 2 := card_equal_eval_le_two _ _ (label_inj p hp) _ _ hd
    apply le_trans (card_union_le ..)
    rw [card_compl,design_check.1,show Fintype.card K = 21 by simp [K]]
    omega
  intro i hi
  simp only [mem_union,mem_compl,eqs,mem_filter,not_or,not_not] at hi
  have hw := hi.1
  let H : Active (oneTag i) := ⟨h,singleton_subset_iff.mpr hw⟩
  let B (j : K) := univ.filter fun u : Block p (oneTag i) =>
    ev (label p j) ((singleFn p i u) H).val = c j
  refine le_trans (card_le_card (t := univ.biUnion B) ?_) ?_
  · intro u hu
    obtain ⟨j,v,hv⟩ := (mem_filter.mp hu).2
    have hxi : tag p (single p i u) ⊆ window h := H.property
    have hyj : tag p (single p j v) ⊆ window h := by
      have hh : tag p (joinOp p a (single p i u)) ⊆ window h := union_subset ha hxi
      rw [hv] at hh
      exact subset_union_right.trans hh
    refine mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have he := congrArg (fun z => ev (label p j) (rd p z h)) hv
    have ez : ev (label p j) (rd p (single p j v) h)=0 := by
      rw [rd,dif_pos hyj]
      exact (v _).property j rfl
    rw [rd_join p _ _ h ha hxi,rd_join p _ _ h hb hyj,eval_half,eval_half,ez,add_zero] at he
    have eu : rd p (single p i u) h = (singleFn p i u H).val := by rw [rd,dif_pos hxi]; rfl
    rw [eu] at he
    exact eq_sub_of_add_eq' ((div_left_inj' h2).mp he)
  apply card_biUnion_le.trans
  rw [show 21*p^25=∑ _ : K,p^25 by simp [K]]
  apply sum_le_sum
  intro j _
  by_cases ij : i=j
  · subst j
    have z : 0 ≠ c i := fun h => hi.2 ⟨hw, (sub_eq_zero.mp h.symm).symm⟩
    simp [B,fun u => ((singleFn p i u) H).property,z]
  have hh := card_section_le ((label_inj p hp).ne ij) H (c j)
  rw [Fintype.card_subtype,ZMod.card,active_single] at hh
  exact le_trans (card_le_card_of_injOn (singleFn p i) (by simp [Set.MapsTo,B])
    (singleFn p i).injective.injOn) hh


theorem separate {k : ℕ} (a b : S p) (X Y : Fin k → S p)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (he : ∀ l, joinOp p a (X l) = joinOp p b (Y l))
    (hk : 10*p^26 + 2*(2^21*(21*p^25)) < k) : tag p b ⊆ tag p a := by
  intro j hj
  by_contra h
  apply hk.not_ge (matchBound p a b X Y hx hy he {j} (by simp) ?_)
  intro i hi
  have no (u) : ¬ Fits p a b (single p i u) := by
    rintro ⟨l,v,hv⟩
    have t : j ∈ tag p (joinOp p b (single p l v)) := mem_union_left _ hj
    rw [← hv,tag_join] at t
    exact hi ((mem_singleton.mp ((mem_union.mp t).resolve_left h)).symm ▸ mem_singleton_self _)
  simp [no]

end
end Counter

open Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513823.main) := by
  classical
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes 200000000
  let : Fact p.Prime := ⟨prime⟩
  have h2 : (2 : F p) ≠ 0 := by
    have t := ZMod.val_natCast_of_lt (show 2 < p by omega)
    norm_num at t
    intro h
    rw [h,ZMod.val_zero] at t
    contradiction
  let n := Fintype.card (S p)
  have hn : 21*p^26 ≤ n := lower p
  have hg : 4*(2^21*(21*p^25))+2 < p^26 := by
    rw [pow_succ p 25]
    have h := Nat.mul_le_mul_left (p^25) hp
    have := pow_pos prime.pos 25
    omega
  have hk : 10*p^26 + 2*(2^21*(21*p^25)) < (n-1)/2 := by omega
  let e : Fin n ≃ S p := (Fintype.equivFin (S p)).symm
  let op (a b : Fin n) := e.symm (joinOp p (e a) (e b))
  have comm (a b : Fin n) : op a b = op b a :=
    congrArg e.symm (comm_join p _ _)
  have dist (a b c : Fin n) : op (op a b) c = op (op a c) (op b c) := by
    simp only [op, Equiv.apply_symm_apply]
    exact congrArg e.symm (dist_join p h2 _ _ _)
  intro hall
  rcases hall n (by omega) op comm dist with hz | ⟨a,b,hab,x,y,hx,hy,hm⟩
  · omega
  have hX := e.injective.comp hx
  have hY := e.injective.comp hy
  have hM (l) : joinOp p (e a) ((e ∘ x) l) = joinOp p (e b) ((e ∘ y) l) :=
    e.symm.injective (hm l).2.2
  have ht := Finset.Subset.antisymm
    (separate p (e b) (e a) _ _ hY hX (fun l => (hM l).symm) hk)
    (separate p _ _ _ _ hX hY hM hk)
  obtain ⟨J,hj,hb⟩ := same p (by omega) h2 _ _ ht (e.injective.ne hab)
  exact hk.not_ge (matchBound p _ _ _ _ hX hY hM J hj hb)
