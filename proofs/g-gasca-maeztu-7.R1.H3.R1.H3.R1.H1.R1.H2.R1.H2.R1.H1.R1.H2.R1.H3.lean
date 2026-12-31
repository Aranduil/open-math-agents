import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Movement and support of the matching family

Each omitted direction has two extra ratios. Their product and their
product after subtracting one depend only on the omitted direction.
Hence two different omissions cannot have a common extra ratio.
Counting the resulting fibres bounds the support. Testing a relation
against signs on extra ratios gives linear independence.
-/

namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical
noncomputable section

variable {α : Type}

structure Grid (α : Type) where
  A : Finset α
  B : Finset ℝ
  C : Finset ℝ
  D : Finset ℝ
  s : α → ℝ
  na : A.card = 7
  nb : B.card = 7
  nc : C.card = 6
  nd : D.card = 6
  si : Set.InjOn s ↑A
  ns : 0 ∉ A.image s
  nt : 0 ∉ B
  nz : 0 ∉ C
  ou : 1 ∉ D
  nu : 0 ∉ D

namespace Grid
variable (g : Grid α)
def P (f : α → ℝ) (p : α) := f p - g.s p
def Q (f : α → ℝ) (p : α) := f p / g.s p
def away (f : α → ℝ) := 0 ∉ g.A.image (g.P f)
def valid (f : α → ℝ) := g.A.image f = g.B
def omC (x : ℝ) (f : α → ℝ) :=
  g.valid f ∧ g.C.erase x ⊆ g.A.image (g.P f) ∧ x ∉ g.A.image (g.P f) ∧ g.D ⊆ g.A.image (g.Q f)
def omD (y : ℝ) (f : α → ℝ) :=
  g.valid f ∧ g.D.erase y ⊆ g.A.image (g.Q f) ∧ y ∉ g.A.image (g.Q f) ∧ g.C ⊆ g.A.image (g.P f)
def L := g.B.sum id - g.A.sum g.s - g.C.sum id
def M := (g.B.prod id) / ((g.A.prod g.s) * g.D.prod id)
def K := (g.A.prod g.s) * (g.D.prod fun y => y-1) / g.C.prod id

theorem row {i : α} (hi : i ∈ g.A) : g.s i ≠ 0 :=
  fun e => g.ns (e ▸ mem_image_of_mem g.s hi)
theorem col {f : α → ℝ} (h : g.valid f) {i : α} (hi : i ∈ g.A) : f i ≠ 0 :=
  fun e => g.nt (h ▸ e ▸ mem_image_of_mem f hi)
theorem link (f : α → ℝ) {i : α} (hi : i ∈ g.A) :
    g.P f i = g.s i * (g.Q f i - 1) := by
  unfold P Q
  field_simp [g.row hi]
theorem atCentre {f : α → ℝ} {i : α} (hi : i ∈ g.A) :
    g.Q f i = 1 ↔ g.P f i = 0 := by
  rw [g.link f hi,mul_eq_zero,or_iff_right (g.row hi),sub_eq_zero]
theorem s0 : g.A.prod g.s ≠ 0 := prod_ne_zero_iff.mpr fun _ hi => g.row hi
theorem c0 : g.C.prod id ≠ 0 := prod_ne_zero_iff.mpr fun x hx e => g.nz ((show x = 0 from e) ▸ hx)
theorem d0 : g.D.prod id ≠ 0 := prod_ne_zero_iff.mpr fun x hx e => g.nu ((show x = 0 from e) ▸ hx)
theorem h0 : (g.D.prod fun y => y-1) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hx e => g.ou ((sub_eq_zero.mp e) ▸ hx)
theorem m0 : g.M ≠ 0 := div_ne_zero
  (prod_ne_zero_iff.mpr fun x hx e => g.nt ((show x = 0 from e) ▸ hx)) (mul_ne_zero g.s0 g.d0)
theorem k0 : g.K ≠ 0 := div_ne_zero (mul_ne_zero g.s0 g.h0) g.c0
theorem link_prod (f : α → ℝ) :
    g.A.prod (g.P f) = g.A.prod g.s * g.A.prod (fun p => g.Q f p - 1) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun _ hi => g.link f hi
theorem totalP {f : α → ℝ} (h : g.valid f) :
    g.A.sum (g.P f) = g.L + g.C.sum id := by
  have ii : Set.InjOn f ↑g.A := card_image_iff.mp (by rw [show g.A.image f = _ from h,g.na,g.nb])
  unfold L P
  rw [sum_sub_distrib,← show (g.A.image f).sum id = g.A.sum f from sum_image ii,
    show g.A.image f = _ from h]
  ring
theorem totalQ {f : α → ℝ} (h : g.valid f) :
    g.A.prod (g.Q f) = g.M * g.D.prod id := by
  have ii : Set.InjOn f ↑g.A := card_image_iff.mp (by rw [show g.A.image f = _ from h,g.na,g.nb])
  unfold M Q
  rw [prod_div_distrib,← show (g.A.image f).prod id = g.A.prod f from prod_image ii,
    show g.A.image f = _ from h]
  have nz := g.d0
  field_simp [g.s0,nz]
theorem fullP {f : α → ℝ} (h : g.valid f) (hc : g.C ⊆ g.A.image (g.P f)) :
    g.L ∈ g.A.image (g.P f) ∧
    ∀ H : ℝ → ℝ, (∏ i ∈ g.A, H (g.P f i)) = H g.L * g.C.prod H := by
  obtain ⟨i,hi,p⟩ := spare (show g.A.card = g.C.card + 1 by rw [g.na,g.nc]) hc
  have eq : g.P f i = g.L := add_right_cancel (((p id).1.symm).trans (g.totalP h))
  exact ⟨mem_image.mpr ⟨i,hi,eq⟩,fun H => by rw [(p H).2,eq]⟩
theorem fullQ {f : α → ℝ} (h : g.valid f) (hd : g.D ⊆ g.A.image (g.Q f)) :
    g.M ∈ g.A.image (g.Q f) ∧
    ∀ H : ℝ → ℝ, (∏ i ∈ g.A, H (g.Q f i)) = H g.M * g.D.prod H := by
  obtain ⟨i,hi,p⟩ := spare (show g.A.card = g.D.card + 1 by rw [g.na,g.nd]) hd
  have eq : g.Q f i = g.M := mul_right_cancel₀ g.d0 (((p id).2.symm).trans (g.totalQ h))
  exact ⟨mem_image.mpr ⟨i,hi,eq⟩,fun H => by rw [(p H).2,eq]⟩
end Grid

end
end OMA.S_g_gasca_maeztu_7.Anchor

namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical
noncomputable section

namespace Grid
variable {α : Type} (g : Grid α)


theorem two_spare {A : Finset α} {C : Finset ℝ} {x : ℝ}
    (n : A.card = 7) (m : C.card = 6) (hx : x ∈ C) {f : α → ℝ}
    (part : C.erase x ⊆ A.image f) :
    ∃ p ∈ A.image f, ∃ q ∈ A.image f,
      ∀ H : ℝ → ℝ,
        (∑ i ∈ A, H (f i)) + H x = H p + H q + C.sum H ∧
        (∏ i ∈ A, H (f i)) * H x = H p * H q * C.prod H := by
  let T := C.erase x
  have nt : T.card = 5 := by unfold T; rw [card_erase_of_mem hx,m]
  have pick : ∀ y ∈ T, ∃ p ∈ A, f p = y := fun _ hy => mem_image.mp (part hy)
  obtain ⟨w,_⟩ := card_pos.mp (show 0 < A.card by omega)
  let _ : Nonempty α := ⟨w⟩
  choose! i hi using pick
  have ii : Set.InjOn i ↑T := by
    intro p hp q hq eq
    rw [← (hi p hp).2,← (hi q hq).2,eq]
  have sub : T.image i ⊆ A := image_subset_iff.mpr fun y hy => (hi y hy).1
  have two : (A \ T.image i).card = 2 := by
    rw [card_sdiff_of_subset sub,card_image_iff.mpr ii,nt,n]
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp two
  have hp := mem_sdiff.mp (show p ∈ A \ T.image i by rw [eq];simp)
  have hq := mem_sdiff.mp (show q ∈ A \ T.image i by rw [eq];simp)
  refine ⟨f p,mem_image_of_mem _ hp.1,f q,mem_image_of_mem _ hq.1,fun H => ?_⟩
  have sumt : (∑ a ∈ T.image i, H (f a)) = T.sum H :=
    (sum_image ii).trans (sum_congr rfl (fun y hy => congrArg H (hi y hy).2))
  have prodt : (∏ a ∈ T.image i, H (f a)) = T.prod H :=
    (prod_image ii).trans (prod_congr rfl (fun y hy => congrArg H (hi y hy).2))
  constructor
  · rw [← sum_sdiff sub,eq,sum_pair ne,sumt,← add_sum_erase _ H hx]
    unfold T
    ring
  rw [← prod_sdiff sub,eq,prod_pair ne,prodt,← mul_prod_erase _ H hx]
  unfold T
  ring

theorem pairC {x : ℝ} (hx : x ∈ g.C) {f : α → ℝ} (h : g.omC x f) :
    ∃ p ∈ g.A.image (g.P f), ∃ q ∈ g.A.image (g.P f),
      p + q = x + g.L ∧ p * q = g.K * (g.M - 1) * x := by
  obtain ⟨p,hp,q,hq,r⟩ := two_spare g.na g.nc hx h.2.1
  obtain ⟨a,b⟩ := r id
  change g.A.sum (g.P f) + x = p + q + g.C.sum id at a
  change g.A.prod (g.P f) * x = p * q * g.C.prod id at b
  rw [g.totalP h.1] at a
  rw [g.link_prod f,(g.fullQ h.1 h.2.2.2).2 (fun y => y-1)] at b
  refine ⟨p,hp,q,hq,by linarith,?_⟩
  unfold K
  have nz := g.c0
  field_simp
  linear_combination -b

theorem pairD {y : ℝ} (hy : y ∈ g.D) {f : α → ℝ} (h : g.omD y f) :
    ∃ p ∈ g.A.image (g.Q f), ∃ q ∈ g.A.image (g.Q f),
      p * q = g.M * y ∧ g.K * (p-1) * (q-1) = g.L * (y-1) := by
  obtain ⟨p,hp,q,hq,r⟩ := two_spare g.na g.nd hy h.2.1
  have b := (r id).2
  have e := (r (fun t => t-1)).2
  change g.A.prod (g.Q f) * y = p * q * g.D.prod id at b
  rw [g.totalQ h.1] at b
  refine ⟨p,hp,q,hq, mul_right_cancel₀ g.d0 (by rw [← b]; ring),?_⟩
  have a := (g.fullP h.1 h.2.2.2).2 id
  change g.A.prod (g.P f) = g.L * g.C.prod id at a
  rw [g.link_prod f] at a
  unfold K
  have nz := g.c0
  field_simp
  linear_combination (y-1)*a - (g.A.prod g.s)*e

end Grid

end
end OMA.S_g_gasca_maeztu_7.Anchor

namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical
noncomputable section
namespace Grid
variable {α : Type} (g : Grid α)


def extra (y p : ℝ) : Prop := ∃ q : ℝ, q ≠ y ∧ p * q = g.M * y ∧ g.K * (p-1) * (q-1) = g.L * (y-1)

/-- A spare ratio belongs to one omission, even with multiplicities. -/
theorem extra_unique {y z p : ℝ} (hy : y ∈ g.D) (_hz : z ∈ g.D) (hp : p ≠ 1)
    (u : g.extra y p) (v : g.extra z p) : y = z := by
  obtain ⟨q,nq,eq,eq'⟩ := u
  obtain ⟨r,_,er,er'⟩ := v
  have p0 : p ≠ 0 := by
    intro z0
    exact mul_ne_zero g.m0 (show y ≠ 0 from fun e => g.nu (e ▸ hy)) (eq.symm.trans (by rw [z0,zero_mul]))
  have a : q * z = r * y := by
    apply mul_left_cancel₀ p0
    rw [← mul_assoc,← mul_assoc,eq,er];ring
  have b : (q-1)*(z-1) = (r-1)*(y-1) := by
    apply mul_left_cancel₀ (mul_ne_zero g.k0 (sub_ne_zero.mpr hp))
    rw [← mul_assoc,← mul_assoc,eq',er'];ring
  by_contra ne
  exact nq (force_pair ne (by linarith) a)

def ready (f : ℝ → α → ℝ) : Prop := ∀ y ∈ g.D, g.omD y (f y) ∧ g.away (f y)
variable {f : ℝ → α → ℝ}

theorem spare_sum (data : g.ready f) {y : ℝ} (hy : y ∈ g.D) :
    ∃ p q, g.extra y p ∧ g.extra y q ∧ p ≠ 1 ∧ q ≠ 1 ∧
      ∀ H : ℝ → ℝ, (∑ i ∈ g.A, H (g.Q (f y) i)) + H y = H p + H q + g.D.sum H := by
  obtain ⟨h,off⟩ := data y hy
  obtain ⟨p,hp,q,hq,r⟩ := two_spare g.na g.nd hy h.2.1
  have a : (∏ i ∈ g.A, g.P (f y) i) = g.L * g.C.prod id := (g.fullP h.1 h.2.2.2).2 id
  have b := (r id).2
  change g.A.prod (g.Q (f y)) * y = p * q * g.D.prod id at b
  rw [g.totalQ h.1] at b
  have m : p * q = g.M * y := mul_right_cancel₀ g.d0 (by rw [← b]; ring)
  have k : g.K * (p-1) * (q-1) = g.L * (y-1) := by
    rw [g.link_prod] at a
    unfold K
    have nz := g.c0
    field_simp
    linear_combination (y-1)*a - (g.A.prod g.s)*(r (fun t => t-1)).2
  have away (z : ℝ) (hz : z ∈ g.A.image (g.Q (f y))) : z ≠ 1 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact fun e => off (mem_image.mpr ⟨_,hi,(g.atCentre hi).mp e⟩)
  exact ⟨p,q,⟨q,fun e => h.2.2.1 (e ▸ hq),m,k⟩,
    ⟨p,fun e => h.2.2.1 (e ▸ hp),by rw [mul_comm,m],by rw [mul_right_comm,k]⟩,
    away p hp,away q hq,fun H => (r H).1⟩

/-- Test a putative linear trade with the sign of its sole spare owner. -/
theorem trade_free (data : g.ready f)
    (t : ℝ → ℝ) (total : ∑ y ∈ g.D, t y = 0)
    (cancel : ∀ H : ℝ → ℝ, ∑ y ∈ g.D, t y * ∑ i ∈ g.A, H (g.Q (f y) i) = 0) :
    ∀ y ∈ g.D, t y = 0 := by
  let H : ℝ → ℝ := fun p => if ∃ y ∈ g.D, g.extra y p ∧ 0 < t y then 1 else -1
  have own (p y : ℝ) (hy : y ∈ g.D) (hp : p ≠ 1) (h : g.extra y p) : t y * H p = |t y| := by
    by_cases a : 0 < t y
    · unfold H
      rw [if_pos ⟨y,hy,h,a⟩,mul_one,abs_of_pos a]
    have n : ¬∃ z ∈ g.D, g.extra z p ∧ 0 < t z := by
      rintro ⟨z,hz,v,b⟩
      exact a ((g.extra_unique hy hz hp h v).symm ▸ b)
    unfold H
    rw [if_neg n,mul_neg_one,abs_of_nonpos (not_lt.mp a)]
  let mass := ∑ y ∈ g.D, |t y|
  have eq : (∑ y ∈ g.D, t y * ∑ i ∈ g.A, H (g.Q (f y) i)) + (∑ y ∈ g.D, t y * H y) =
      2*mass + (∑ y ∈ g.D, t y) * ∑ y ∈ g.D, H y := by
    unfold mass
    rw [← sum_add_distrib, mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro y hy
    obtain ⟨p,q,u,v,np,nq,sum⟩ := g.spare_sum data hy
    rw [← mul_add,sum,mul_add,mul_add,own p y hy np u,own q y hy nq v,two_mul]
  have bound : (∑ y ∈ g.D, t y * H y) ≤ mass := by
    apply sum_le_sum
    intro y _
    unfold H
    split
    · rw [mul_one];exact le_abs_self _
    rw [mul_neg_one]
    exact neg_le_abs _
  rw [cancel,total] at eq
  intro y hy
  have z : |t y| ≤ mass := single_le_sum (f := fun x => |t x|) (fun _ _ => abs_nonneg _) hy
  exact abs_eq_zero.mp (by linarith [abs_nonneg (t y)])
end Grid
end
end OMA.S_g_gasca_maeztu_7.Anchor

namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical
noncomputable section
namespace Grid
variable {α : Type} (g : Grid α)


variable {f : ℝ → α → ℝ}

/-- Count cells by ratio. All but one assignment contribute at most one
    occurrence for each target ratio. The exceptional assignment contributes
    at most the number of active cells of the given ratio. -/
theorem fibres (data : g.ready f)
    (z : ℝ) :
    let S := g.D.biUnion fun y => g.A.image fun i => (i,f y i)
    let R := fun e : α × ℝ => e.2 / g.s e.1
    (∑ y ∈ g.D, (g.A.filter fun i => g.Q (f y) i = z).card) ≤
      (S.filter fun e => R e = z).card + (if z ∈ g.D then 4 else 0) := by
  let S := g.D.biUnion fun y => g.A.image fun i => (i,f y i)
  let R := fun e : α × ℝ => e.2 / g.s e.1
  let J := fun y => g.A.filter fun i => g.Q (f y) i = z
  let T := S.filter fun e => R e = z
  have bound (y) (hy : y ∈ g.D) : (J y).card ≤ T.card := by
    let F := fun i => (i,f y i)
    have ii : Function.Injective F := fun _ _ e => congrArg Prod.fst e
    rw [← card_image_of_injective (J y) ii]
    refine card_le_card (image_subset_iff.mpr ?_)
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ h⟩,h'⟩
  have regular (y) (hy : y ∈ g.D) (n : ¬g.extra y z) :
      (J y).card + (if y = z then 1 else 0) = if z ∈ g.D then 1 else 0 := by
    obtain ⟨p,q,hp,hq,_,_,sum⟩ := g.spare_sum data hy
    have pn : p ≠ z := fun e => n (e ▸ hp)
    have qn : q ≠ z := fun e => n (e ▸ hq)
    have w := sum (fun x => if x = z then 1 else 0)
    rw [if_neg pn,if_neg qn,zero_add,zero_add,sum_ite_eq'] at w
    have j : ((J y).card : ℝ) = ∑ i ∈ g.A, if g.Q (f y) i = z then 1 else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [← j] at w
    exact_mod_cast w
  have pos : g.D.Nonempty := card_pos.mp (by rw [g.nd]; decide)
  obtain ⟨t,ht,un⟩ : ∃ t ∈ g.D, ∀ y ∈ g.D.erase t, ¬ g.extra y z := by
    by_cases haveZ : ∃ t ∈ g.D, g.extra t z
    · obtain ⟨t,ht,hz⟩ := haveZ
      refine ⟨t,ht,fun y hy h => ?_⟩
      by_cases z1 : z = 1
      · obtain ⟨q,_,_,e⟩ := hz
        rw [z1,sub_self,mul_zero,zero_mul] at e
        have l : g.L ≠ 0 := fun z0 =>
          (data t ht).2 (z0 ▸ (g.fullP (data t ht).1.1 (data t ht).1.2.2.2).1)
        exact mul_ne_zero l (sub_ne_zero.mpr (show t ≠ 1 from fun a => g.ou (a ▸ ht))) e.symm
      exact (mem_erase.mp hy).1 (g.extra_unique (mem_erase.mp hy).2 ht z1 h hz)
    push Not at haveZ
    obtain ⟨t,ht⟩ := pos
    exact ⟨t,ht,fun y hy => haveZ y (mem_of_mem_erase hy)⟩
  change (∑ y ∈ g.D, (J y).card) ≤ T.card + _
  rw [← add_sum_erase _ _ ht]
  by_cases zd : z ∈ g.D
  · rw [if_pos zd]
    have small (y) (hy : y ∈ g.D.erase t) : (J y).card ≤ 1 := by
      have eq := regular y (mem_of_mem_erase hy) (un y hy)
      rw [if_pos zd] at eq
      omega
    have miss : J z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨h,e⟩ := mem_filter.mp hi
      exact (data z zd).1.2.2.1 (mem_image.mpr ⟨_,h,e⟩)
    by_cases tz : z = t
    · subst t
      have step := sum_le_sum small
      rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem zd,g.nd] at step
      have t0 : 1 ≤ T.card := by
        obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (g.D.erase z).card by rw [card_erase_of_mem zd,g.nd];decide)
        have eq := regular y (mem_of_mem_erase hy) (un y hy)
        rw [if_neg (mem_erase.mp hy).1,if_pos zd] at eq
        exact le_trans (by omega : 1 ≤ (J y).card) (bound y (mem_of_mem_erase hy))
      rw [miss,card_empty]
      omega
    have zt := mem_erase.mpr ⟨tz,zd⟩
    rw [← add_sum_erase _ _ zt,miss,card_empty,zero_add]
    apply Nat.add_le_add (bound t ht)
    have step := sum_le_sum (s := (g.D.erase t).erase z)
      (fun y hy => small y (mem_of_mem_erase hy))
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem zt,card_erase_of_mem ht,g.nd] at step
    exact step
  rw [if_neg zd]
  apply Nat.add_le_add (bound t ht)
  have none (y) (hy : y ∈ g.D.erase t) : (J y).card = 0 := by
    have eq := regular y (mem_of_mem_erase hy) (un y hy)
    rw [if_neg zd] at eq
    omega
  exact (sum_eq_zero none).le

theorem support_lb (data : g.ready f) :
    18 ≤ (g.D.biUnion fun y => g.A.image fun i => (i,f y i)).card := by
  let S := g.D.biUnion fun y => g.A.image fun i => (i,f y i)
  let R := fun e : α × ℝ => e.2 / g.s e.1
  let T := g.D ∪ S.image R
  have mass (y) (hy : y ∈ g.D) :
      (∑ z ∈ T, (g.A.filter fun i => g.Q (f y) i = z).card) = 7 := by
    rw [← card_eq_sum_card_fiberwise (f := g.Q (f y)) ?_,g.na]
    intro i hi
    exact mem_union_right _ (mem_image.mpr ⟨(i,f y i),
      mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ hi⟩,rfl⟩)
  have est := sum_le_sum (s := T) (fun z _ => g.fibres data z)
  change (∑ z ∈ T, ∑ y ∈ g.D, (g.A.filter fun i => g.Q (f y) i = z).card) ≤
    ∑ z ∈ T, ((S.filter fun e => R e = z).card + if z ∈ g.D then 4 else 0) at est
  have hit : T.filter (· ∈ g.D) = g.D := by ext z;simp [T]
  rw [sum_comm,sum_congr rfl mass,sum_const,smul_eq_mul,g.nd,sum_add_distrib,
     ← card_eq_sum_card_fiberwise (f := R) (fun e he => mem_union_right _ (mem_image_of_mem _ he)),
     ← sum_filter,hit,sum_const,smul_eq_mul,g.nd] at est
  change 18 ≤ S.card
  omega
/-- No cell lies in all six transversals. -/
theorem moving (data : g.ready f) (i : α) (hi : i ∈ g.A)
    (b : ℝ) : ∃ y ∈ g.D, f y i ≠ b := by
  by_contra! common
  let z := b / g.s i
  have qr (y) (hy : y ∈ g.D) : g.Q (f y) i = z := by
    unfold Q
    rw [common y hy]
  have miss : z ∉ g.D := fun h => (data z h).1.2.2.1 (mem_image.mpr ⟨_,hi,qr _ h⟩)
  have claim (y) (hy : y ∈ g.D) : g.extra y z := by
    obtain ⟨p,q,u,v,_,_,sum⟩ := g.spare_sum data hy
    by_contra ne
    have pn : p ≠ z := fun e => ne (e ▸ u)
    have qn : q ≠ z := fun e => ne (e ▸ v)
    have bad := sum (fun w => if w = z then 1 else 0)
    have yn : y ≠ z := fun e => miss (e ▸ hy)
    rw [if_neg pn,if_neg qn,sum_ite_eq',if_neg miss,if_neg yn,← sum_filter,
      sum_const,nsmul_eq_mul,mul_one] at bad
    have pos := card_pos.mpr (show (g.A.filter fun j => g.Q (f y) j = z).Nonempty from
      ⟨i,mem_filter.mpr ⟨hi,qr y hy⟩⟩)
    have hp : (0:ℝ) < (g.A.filter fun j => g.Q (f y) j = z).card := by exact_mod_cast pos
    linarith
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < g.D.card by rw [g.nd];decide)
  have nz : z ≠ 1 := fun e => (data u hu).2
    (mem_image.mpr ⟨_,hi,(g.atCentre hi).mp ((qr u hu).trans e)⟩)
  exact uv (g.extra_unique hu hv nz (claim _ hu) (claim _ hv))
end Grid
end
end OMA.S_g_gasca_maeztu_7.Anchor


open Finset OMA.S_g_gasca_maeztu_7.Anchor
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro A B C D na nb nc nd sa sb sc sd od f hf
  let g : Grid ℝ := ⟨A,B,C,D,id,na,nb,nc,nd,fun _ _ _ _ h => h,
    by simpa using sa,sb,sc,od,sd⟩
  have data : g.ready f := by
    intro y hy
    obtain ⟨e,c,z,d,m⟩ := hf y hy
    exact ⟨⟨e,d,m,c⟩,z⟩
  exact ⟨g.moving data,g.support_lb data,g.trade_free data⟩
