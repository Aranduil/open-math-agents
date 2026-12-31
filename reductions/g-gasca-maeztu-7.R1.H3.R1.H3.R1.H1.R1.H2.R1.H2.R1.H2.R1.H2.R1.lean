import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Centred matchings and additive constraints

A row and a column have values a and b, with difference b − a and
ratio b / a. Every permutation gives the same sum of differences and
the same product of ratios. Multiplying b − a = a(b / a − 1) relates
these two descriptions even when an individual position is erased.

In one family, the six permutations have fixed positions. Their row
values are determined by the omitted labels by a fractional linear map,
so all six values are distinct. If the other family omits differences,
this gives H1. If it omits ratios, one extra difference L occurs in
every permutation in it. All six permutations cannot put L in the same
position, since a shared position has a mark omitted by one of them.
This gives H2. Both child statements involve differences only.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical

/-- Six differences and shifted harmonic pairs. -/
def H1 : Prop :=
  ∀ A B S C : Finset ℝ, A.card = 7 → B.card = 7 → S.card = 6 → S ⊆ A ∩ B →
    C.card = 6 → 0 ∉ C →
    (∀ x ∈ C, 3 ≤ (A.filter fun a => a + x ∈ B).card) →
    (∀ s ∈ S, ∃ w : ℝ → ℝ, A.image w = B ∧ w s = s ∧
      C ⊆ A.image fun a => w a - a) →
    ∀ H : ℝ, H ≠ 0 →
    (∀ x ∈ C, ∃ p q : ℝ, (∃ a ∈ A, a + p ∈ B) ∧ (∃ a ∈ A, a + q ∈ B) ∧
      p + q = x ∧ p * q = H * x) → False

/-- Six differences with a common shifted slot and six fixed points. -/
def H2 : Prop :=
  ∀ A B S C : Finset ℝ, A.card = 7 → B.card = 7 → S.card = 6 → S ⊆ A ∩ B →
    C.card = 6 → 0 ∉ C →
    ∀ L K : ℝ, L ≠ 0 → K ≠ 0 → L = B.sum id - A.sum id - C.sum id →
    2 ≤ (A.filter fun a => a + L ∈ B).card →
    (∃ w : ℝ → ℝ, A.image w = B ∧ C ⊆ A.image fun a => w a - a) →
    (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun a => a + x ∈ B).card ∧
      ∃ a ∈ A, a + (x + L) ∈ B) →
    (∀ s ∈ S, ∃ x ∈ C, s * (x + L) = K * x) → False

theorem two_spare {α : Type} {A : Finset α} {C : Finset ℝ} {x : ℝ}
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

set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro arithmeticA arithmeticM X gc line cap unique a b c d la lb lc ld na nb nc nd ab gap cd U s t u v si ti uv un sn tn k kn kc kd hit cell two f pick shared six cycle dense
  have subline (L) (h : line L) : L ⊆ X := by
    obtain ⟨z,_,eq⟩ := h
    rw [eq]
    exact filter_subset _ _
  have sub : c ∪ d ⊆ U := fun _ hp => mem_sdiff.mpr
    ⟨union_subset (subline c lc) (subline d ld) hp,disjoint_right.mp gap hp⟩
  have cl {y} (hy : y ∈ c) : y ∈ U := sub (mem_union_left _ hy)
  have dl {y} (hy : y ∈ d) : y ∈ U := sub (mem_union_right _ hy)
  have vc : Set.InjOn v ↑c := by
    intro i hi j hj eq
    exact uv (cl hi) (cl hj)
      (Prod.ext (((kc i (cl hi)).mp hi).trans ((kc j (cl hj)).mp hj).symm) eq)
  have ud : Set.InjOn (fun y => u y / k) ↑d := by
    intro i hi j hj eq
    exact uv (dl hi) (dl hj)
      (Prod.ext ((div_left_inj' kn).mp eq)
        (((kd i (dl hi)).mp hi).trans ((kd j (dl hj)).mp hj).symm))

  let A := a
  let B := b.image t
  let C := c.image v
  let D := d.image fun y => u y / k
  let rowCoord := fun p : ℝ × ℝ => k * s p
  have nA : A.card = 7 := na
  have nB : B.card = 7 := (card_image_iff.mpr ti).trans nb
  have nC : C.card = 6 := (card_image_iff.mpr vc).trans nc
  have nD : D.card = 6 := (card_image_iff.mpr ud).trans nd
  have rowInj : Set.InjOn rowCoord ↑A := fun _ hi _ hj eq => si hi hj (mul_left_cancel₀ kn eq)
  have rowNz : 0 ∉ A.image rowCoord := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact mul_ne_zero kn (sn _ hi) eq
  have colNz : 0 ∉ B := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact tn _ hi eq
  have C0 : 0 ∉ C := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact disjoint_left.mp cd hi ((kd _ (cl hi)).mpr eq)
  have D1 : 1 ∉ D := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact disjoint_right.mp cd hi ((kc _ (dl hi)).mpr ((div_eq_one_iff_eq kn).mp eq))
  have D0 : 0 ∉ D := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact div_ne_zero (un _ (dl hi)) kn eq

  let P (f : (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ)) := f p - rowCoord p
  let Q (f : (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ)) := f p / rowCoord p
  let off (f : (ℝ × ℝ) → ℝ) := 0 ∉ A.image (P f)
  let valid (f : (ℝ × ℝ) → ℝ) := A.image f = B
  let omC (x : ℝ) (f : (ℝ × ℝ) → ℝ) :=
    valid f ∧ C.erase x ⊆ A.image (P f) ∧ x ∉ A.image (P f) ∧ D ⊆ A.image (Q f)
  let omD (y : ℝ) (f : (ℝ × ℝ) → ℝ) :=
    valid f ∧ D.erase y ⊆ A.image (Q f) ∧ y ∉ A.image (Q f) ∧ C ⊆ A.image (P f)
  let L := B.sum id - A.sum rowCoord - C.sum id
  let M := (B.prod id) / ((A.prod rowCoord) * D.prod id)
  let K := (A.prod rowCoord) * (D.prod fun y => y-1) / C.prod id

  have row {i : (ℝ × ℝ)} (hi : i ∈ A) : rowCoord i ≠ 0 :=
    fun e => rowNz (e ▸ mem_image_of_mem rowCoord hi)
  have link (f : (ℝ × ℝ) → ℝ) {i : (ℝ × ℝ)} (hi : i ∈ A) :
      P f i = rowCoord i * (Q f i - 1) := by
    unfold P Q
    field_simp [row hi]
  have atCentre {f : (ℝ × ℝ) → ℝ} {i : (ℝ × ℝ)} (hi : i ∈ A) :
      Q f i = 1 ↔ P f i = 0 := by
    rw [link f hi,mul_eq_zero,or_iff_right (row hi),sub_eq_zero]
  have s0 : A.prod rowCoord ≠ 0 := prod_ne_zero_iff.mpr fun _ hi => row hi
  have c0 : C.prod id ≠ 0 := prod_ne_zero_iff.mpr fun x hx e => C0 ((show x = 0 from e) ▸ hx)
  have d0 : D.prod id ≠ 0 := prod_ne_zero_iff.mpr fun x hx e => D0 ((show x = 0 from e) ▸ hx)
  have h0 : (D.prod fun y => y-1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hx e => D1 ((sub_eq_zero.mp e) ▸ hx)
  have k0 : K ≠ 0 := div_ne_zero (mul_ne_zero s0 h0) c0
  have link_prod (f : (ℝ × ℝ) → ℝ) :
      A.prod (P f) = A.prod rowCoord * A.prod (fun p => Q f p - 1) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun _ hi => link f hi
  have totalP {f : (ℝ × ℝ) → ℝ} (h : valid f) :
      A.sum (P f) = L + C.sum id := by
    have ii : Set.InjOn f ↑A := card_image_iff.mp (by rw [show A.image f = _ from h,nA,nB])
    unfold L P
    rw [sum_sub_distrib,← show (A.image f).sum id = A.sum f from sum_image ii,
      show A.image f = _ from h]
    ring
  have totalQ {f : (ℝ × ℝ) → ℝ} (h : valid f) :
      A.prod (Q f) = M * D.prod id := by
    have ii : Set.InjOn f ↑A := card_image_iff.mp (by rw [show A.image f = _ from h,nA,nB])
    unfold M Q
    rw [prod_div_distrib,← show (A.image f).prod id = A.prod f from prod_image ii,
      show A.image f = _ from h]
    have nz := d0
    field_simp [s0,nz]
  have fullP {f : (ℝ × ℝ) → ℝ} (h : valid f) (hc : C ⊆ A.image (P f)) :
      L ∈ A.image (P f) ∧
      ∀ H : ℝ → ℝ, (∏ i ∈ A, H (P f i)) = H L * C.prod H := by
    obtain ⟨i,hi,p⟩ := spare (show A.card = C.card + 1 by rw [nA,nC]) hc
    have eq : P f i = L := add_right_cancel (((p id).1.symm).trans (totalP h))
    exact ⟨mem_image.mpr ⟨i,hi,eq⟩,fun H => by rw [(p H).2,eq]⟩
  have fullQ {f : (ℝ × ℝ) → ℝ} (h : valid f) (hd : D ⊆ A.image (Q f)) :
      M ∈ A.image (Q f) ∧
      ∀ H : ℝ → ℝ, (∏ i ∈ A, H (Q f i)) = H M * D.prod H := by
    obtain ⟨i,hi,p⟩ := spare (show A.card = D.card + 1 by rw [nA,nD]) hd
    have eq : Q f i = M := mul_right_cancel₀ d0 (((p id).2.symm).trans (totalQ h))
    exact ⟨mem_image.mpr ⟨i,hi,eq⟩,fun H => by rw [(p H).2,eq]⟩

  have pairC {x : ℝ} (hx : x ∈ C) {f : (ℝ × ℝ) → ℝ} (h : omC x f) :
      ∃ p ∈ A.image (P f), ∃ q ∈ A.image (P f),
        p + q = x + L ∧ p * q = K * (M - 1) * x := by
    obtain ⟨p,hp,q,hq,r⟩ := two_spare nA nC hx h.2.1
    obtain ⟨a,b⟩ := r id
    change A.sum (P f) + x = p + q + C.sum id at a
    change A.prod (P f) * x = p * q * C.prod id at b
    rw [totalP h.1] at a
    rw [link_prod f,(fullQ h.1 h.2.2.2).2 (fun y => y-1)] at b
    refine ⟨p,hp,q,hq,by linarith,?_⟩
    unfold K
    have nz := c0
    field_simp
    linear_combination -b

  have centerC {x : ℝ} {f : (ℝ × ℝ) → ℝ} (h : omC x f) {i : (ℝ × ℝ)}
      (hi : i ∈ A) (hit : P f i = 0) : M = 1 := by
    have q := (atCentre hi).mpr hit
    have a := (fullQ h.1 h.2.2.2).2 (fun t => t-1)
    have b : (∏ p ∈ A, (Q f p-1)) = 0 := prod_eq_zero hi (sub_eq_zero.mpr q)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (a.symm.trans b)).resolve_right h0)

  have centerD {y : ℝ} {f : (ℝ × ℝ) → ℝ} (h : omD y f) {i : (ℝ × ℝ)}
      (hi : i ∈ A) (hit : P f i = 0) : L = 0 := by
    have a := (fullP h.1 h.2.2.2).2 id
    have b : (∏ p ∈ A, P f p) = 0 := prod_eq_zero hi hit
    exact (mul_eq_zero.mp (a.symm.trans b)).resolve_right c0

  have avoidC {x : ℝ} {f : (ℝ × ℝ) → ℝ} (h : omC x f) (away : off f) : M ≠ 1 := by
    intro e
    obtain ⟨i,hi,eq⟩ := mem_image.mp (fullQ h.1 h.2.2.2).1
    exact away (mem_image.mpr ⟨_,hi,(atCentre hi).mp (eq.trans e)⟩)
  have avoidD {y : ℝ} {f : (ℝ × ℝ) → ℝ} (h : omD y f) (away : off f) : L ≠ 0 :=
    fun e => away (e ▸ (fullP h.1 h.2.2.2).1)

  have anchorC {x : ℝ} (hx : x ∈ C) {f : (ℝ × ℝ) → ℝ} (h : omC x f) {i : (ℝ × ℝ)}
      (hi : i ∈ A) (hit : P f i = 0) :
      rowCoord i * (x + L) = K * x := by
    let R := A.erase i
    have n : R.card = 6 := by unfold R; rw [card_erase_of_mem hi,nA]
    have d : D ⊆ R.image (Q f) := erase_off h.2.2.2
      (fun e => D1 ((atCentre hi).mpr hit ▸ e))
    have c : C.erase x ⊆ R.image (P f) := erase_off h.2.1
      (fun e => C0 (hit ▸ mem_of_mem_erase e))
    have ds : R.image (Q f) = D :=
      (eq_of_subset_of_card_le d (card_image_le.trans_eq (n.trans nD.symm))).symm
    have di : Set.InjOn (Q f) ↑R := card_image_iff.mp (by rw [ds,nD,n])
    have b : (∏ p ∈ R, (Q f p - 1)) = (∏ y ∈ D, (y-1)) := by
      rw [← ds,prod_image di]
    obtain ⟨j,_,a⟩ := spare (show R.card = (C.erase x).card + 1 by
      rw [card_erase_of_mem hx,nC,n]) c
    have sm := totalP h.1
    rw [← add_sum_erase A (P f) hi,hit,zero_add] at sm
    have move : P f j = x + L := by
      have s := (a id).1
      have cc := add_sum_erase C id hx
      change R.sum (P f) = L + C.sum id at sm
      simp only [id_eq] at s cc sm
      linarith

    have pp : R.prod (P f) = (x + L) * (C.erase x).prod id := by
      exact (a id).2.trans (by rw [move]; rfl)
    have eq : R.prod (P f) = R.prod rowCoord * (D.prod fun y => y-1) := by
      rw [← b,← prod_mul_distrib]
      exact prod_congr rfl fun _ hp => link f (mem_of_mem_erase hp)
    have kh : K * C.prod id = A.prod rowCoord * (D.prod fun y => y-1) := by
      exact div_mul_cancel₀ _ c0
    apply mul_right_cancel₀ c0
    rw [mul_right_comm K x,kh,← mul_prod_erase C id hx,← mul_prod_erase A rowCoord hi]
    change rowCoord i * (x + L) * (x * (C.erase x).prod id) =
      rowCoord i * R.prod rowCoord * (D.prod fun y => y - 1) * x
    linear_combination (rowCoord i * x) * (pp.symm.trans eq)

  have anchorD {y : ℝ} (hy : y ∈ D) {f : (ℝ × ℝ) → ℝ} (h : omD y f) {i : (ℝ × ℝ)}
      (hi : i ∈ A) (hit : P f i = 0) :
      rowCoord i * (y - 1) = K * (M * y - 1) := by
    let R := A.erase i
    have n : R.card = 6 := by unfold R; rw [card_erase_of_mem hi,nA]
    have q := (atCentre hi).mpr hit
    have c : C ⊆ R.image (P f) := erase_off h.2.2.2 (fun e => C0 (hit ▸ e))
    have d : D.erase y ⊆ R.image (Q f) := erase_off h.2.1
      (fun e => D1 (q ▸ mem_of_mem_erase e))
    have cs : R.image (P f) = C :=
      (eq_of_subset_of_card_le c (card_image_le.trans_eq (n.trans nC.symm))).symm
    have ci : Set.InjOn (P f) ↑R := card_image_iff.mp (by rw [cs,nC,n])
    have b : R.prod (P f) = C.prod id := by
      rw [← cs,prod_image ci]
      rfl
    obtain ⟨j,_,a⟩ := spare (show R.card = (D.erase y).card + 1 by
      rw [card_erase_of_mem hy,nD,n]) d
    have sm := totalQ h.1
    rw [← mul_prod_erase A (Q f) hi,q,one_mul] at sm
    have move : Q f j = M * y := by
      have s := (a id).2
      change R.prod (Q f) = M * D.prod id at sm
      rw [← mul_prod_erase D id hy,← mul_assoc] at sm
      have hn : (D.erase y).prod id ≠ 0 := prod_ne_zero_iff.mpr fun t ht e =>
        D0 ((show t = 0 from e) ▸ mem_of_mem_erase ht)
      exact mul_right_cancel₀ hn (s.symm.trans sm)
    have pp := (a (fun t => t-1)).2
    rw [move] at pp
    have eq : C.prod id = R.prod rowCoord * ((M * y-1) * ((D.erase y).prod fun t => t-1)) := by
      rw [← b,← pp,← prod_mul_distrib]
      exact prod_congr rfl fun _ hp => link f (mem_of_mem_erase hp)
    have kh : K * C.prod id = A.prod rowCoord * (D.prod fun t => t-1) :=
      div_mul_cancel₀ _ c0
    apply mul_right_cancel₀ c0
    rw [mul_right_comm K (M * y - 1),kh,← mul_prod_erase A rowCoord hi,
      ← mul_prod_erase D (fun t => t-1) hy,eq]
    unfold R
    ring

  let rows := A.image rowCoord
  have rows_card : rows.card = 7 := (card_image_iff.mpr rowInj).trans nA

  have transport {f : (ℝ × ℝ) → ℝ} (h : valid f) :
      ∃ w : ℝ → ℝ, rows.image w = B ∧ ∀ i ∈ A, w (rowCoord i) = f i := by
    obtain ⟨a,_⟩ := card_pos.mp (show 0 < A.card by rw [nA]; decide)
    let _ : Nonempty (ℝ × ℝ) := ⟨a⟩
    have lift : ∀ x ∈ rows, ∃ i ∈ A, rowCoord i = x := fun _ hx => mem_image.mp hx
    choose! t ht using lift
    have agree (i) (hi : i ∈ A) : t (rowCoord i) = i := by
      obtain ⟨j,e⟩ := ht (rowCoord i) (mem_image_of_mem rowCoord hi)
      exact rowInj j hi e
    refine ⟨fun p => f (t p),?_,fun i hi => congrArg f (agree _ hi)⟩
    unfold rows
    rw [image_image]
    exact (image_congr fun i hi => congrArg f (agree i hi)).trans h

  have many {p : ℝ → Prop} [DecidablePred p] (h : 3 ≤ (A.filter fun i => p (rowCoord i)).card) :
      3 ≤ (rows.filter p).card := by
    have ii : Set.InjOn rowCoord ↑(A.filter fun i => p (rowCoord i)) :=
      fun _ hi _ hj => rowInj (mem_filter.mp hi).1 (mem_filter.mp hj).1
    rw [← card_image_iff.mpr ii] at h
    exact h.trans (card_le_card (image_subset_iff.mpr (fun i hi =>
      mem_filter.mpr ⟨mem_image_of_mem rowCoord (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)))

  have slotP {f : (ℝ × ℝ) → ℝ} (h : valid f) {x} (hx : x ∈ A.image (P f)) :
      ∃ a ∈ rows, a + x ∈ B := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨_,mem_image_of_mem rowCoord hi,by
      unfold P
      rw [show rowCoord i+(f i-rowCoord i) = f i by ring,← show A.image f = _ from h]
      exact mem_image_of_mem _ hi⟩

  have centeredP {x : ℝ} (hx : x ∈ C) {f : (ℝ × ℝ) → ℝ} (h : omC x f)
      {i : (ℝ × ℝ)} (hi : i ∈ A) (hit : P f i = 0) :
      rowCoord i ∈ rows ∩ B ∧ rowCoord i * (x + L) = K * x ∧
      ∃ w : ℝ → ℝ, rows.image w = B ∧ w (rowCoord i) = rowCoord i ∧
        D ⊆ rows.image fun p => w p / p := by
    obtain ⟨w,hw,he⟩ := transport h.1
    have eq : w (rowCoord i) = rowCoord i := (he i hi).trans (sub_eq_zero.mp hit)
    have rc : rowCoord i ∈ rows := mem_image_of_mem _ hi
    exact ⟨mem_inter.mpr ⟨rc,hw ▸ mem_image.mpr ⟨_,rc,eq⟩⟩,
      anchorC hx h hi hit,w,hw,eq,by
        intro y hy
        obtain ⟨p,hp,rfl⟩ := mem_image.mp (h.2.2.2 hy)
        exact mem_image.mpr ⟨_,mem_image_of_mem rowCoord hp,by rw [he p hp]⟩⟩

  have centeredQ {x : ℝ} (hx : x ∈ D) {f : (ℝ × ℝ) → ℝ} (h : omD x f)
      {i : (ℝ × ℝ)} (hi : i ∈ A) (hit : P f i = 0) :
      rowCoord i ∈ rows ∩ B ∧ rowCoord i * (x - 1) = K * (M * x - 1) ∧
      ∃ w : ℝ → ℝ, rows.image w = B ∧ w (rowCoord i) = rowCoord i ∧
        C ⊆ rows.image fun p => w p - p := by
    obtain ⟨w,hw,he⟩ := transport h.1
    have eq : w (rowCoord i) = rowCoord i := (he i hi).trans (sub_eq_zero.mp hit)
    have rc : rowCoord i ∈ rows := mem_image_of_mem _ hi
    exact ⟨mem_inter.mpr ⟨rc,hw ▸ mem_image.mpr ⟨_,rc,eq⟩⟩,
      anchorD hx h hi hit,w,hw,eq,by
        intro y hy
        obtain ⟨p,hp,rfl⟩ := mem_image.mp (h.2.2.2 hy)
        exact mem_image.mpr ⟨_,mem_image_of_mem rowCoord hp,by rw [he p hp]⟩⟩

  have centreC (h : H2)
      (rich : ∀ x ∈ C, 3 ≤ (A.filter fun p => rowCoord p + x ∈ B).card)
      (wide : 2 ≤ (rows.filter fun t => t + L ∈ B).card)
      (centre : ∀ x ∈ C, ∃ f, omC x f ∧ ∃ i ∈ A, P f i = 0)
      (away : ∀ y ∈ D, ∃ f, omD y f ∧ off f) : False := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < D.card by rw [nD];decide)
    obtain ⟨_,fz,az⟩ := away z hz
    have ln := avoidD fz az
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < C.card by rw [nC];decide)
    obtain ⟨_,ft,_,it,ct⟩ := centre t ht
    have mu := centerC ft it ct
    have step : ∀ x ∈ C, ∃ a ∈ rows ∩ B, a * (x + L) = K * x ∧
        ∃ w : ℝ → ℝ, rows.image w = B ∧ w a = a ∧
          D ⊆ rows.image fun p => w p / p := by
      intro x hx
      obtain ⟨f,hf,i,hi,e⟩ := centre x hx
      exact ⟨rowCoord i,centeredP hx hf hi e⟩
    choose! a ha using step
    have inj : Set.InjOn a ↑C := by
      intro x hx y hy eq
      have nx : a x ≠ 0 := fun e => rowNz (e ▸ (mem_inter.mp (ha x hx).1).1)
      have xh := (ha x hx).2.1
      have yh := (ha y hy).2.1
      rw [← eq] at yh
      apply mul_left_cancel₀ (mul_ne_zero nx ln)
      linear_combination x*yh - y*xh
    have sumrow : rows.sum id = A.sum rowCoord := sum_image rowInj
    have balance : L = B.sum id - rows.sum id - C.sum id :=
      congrArg (fun z => B.sum id - z - C.sum id) sumrow.symm
    apply h rows B (C.image a) C rows_card nB
      ((card_image_iff.mpr inj).trans nC) (image_subset_iff.mpr fun x hx => (ha x hx).1)
      nC C0 L K ln k0 balance wide
    · obtain ⟨w,hw,he⟩ := transport fz.1
      refine ⟨w,hw,?_⟩
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (fz.2.2.2 hx)
      exact mem_image.mpr ⟨_,mem_image_of_mem rowCoord hp,by rw [he p hp]⟩
    · intro x hx
      have xm : x ≠ -L := by
        intro e
        have aa := (ha x hx).2.1
        rw [show x + L = 0 by rw [e,neg_add_cancel],mul_zero] at aa
        have xn : x ≠ 0 := fun h => C0 (h ▸ hx)
        exact mul_ne_zero k0 xn aa.symm
      refine ⟨xm,many (p := fun t => t+x ∈ B) (rich x hx),?_⟩
      obtain ⟨f,hf,_,_,_⟩ := centre x hx
      obtain ⟨p,hp,q,hq,b,prod⟩ := pairC hx hf
      rw [mu,sub_self,mul_zero,zero_mul] at prod
      apply slotP hf.1
      rw [← b]
      rcases mul_eq_zero.mp prod with rfl | rfl
      · rwa [zero_add]
      rwa [add_zero]
    · intro s hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      exact ⟨x,hx,(ha x hx).2.1⟩

  have centreD (h : H1)
      (rich : ∀ x ∈ C, 3 ≤ (A.filter fun p => rowCoord p + x ∈ B).card)
      (centre : ∀ y ∈ D, ∃ f, omD y f ∧ ∃ i ∈ A, P f i = 0)
      (away : ∀ x ∈ C, ∃ f, omC x f ∧ off f) : False := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.card by rw [nC];decide)
    obtain ⟨_,fz,az⟩ := away z hz
    have mn := avoidC fz az
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < D.card by rw [nD];decide)
    obtain ⟨_,ft,_,it,ct⟩ := centre t ht
    have zero := centerD ft it ct
    have step : ∀ x ∈ D, ∃ a ∈ rows ∩ B, a * (x - 1) = K * (M*x - 1) ∧
        ∃ w : ℝ → ℝ, rows.image w = B ∧ w a = a ∧
          C ⊆ rows.image fun p => w p - p := by
      intro x hx
      obtain ⟨f,hf,i,hi,e⟩ := centre x hx
      exact ⟨rowCoord i,centeredQ hx hf hi e⟩
    choose! a ha using step
    have inj : Set.InjOn a ↑D := by
      intro x hx y hy eq
      have xh := (ha x hx).2.1
      have yh := (ha y hy).2.1
      rw [← eq] at yh
      apply mul_left_cancel₀ (mul_ne_zero k0 (sub_ne_zero.mpr mn))
      linear_combination (y-1)*xh - (x-1)*yh
    apply h rows B (D.image a) C rows_card nB
      ((card_image_iff.mpr inj).trans nD) (image_subset_iff.mpr fun x hx => (ha x hx).1)
      nC C0 _ _ (K * (M - 1)) (mul_ne_zero k0 (sub_ne_zero.mpr mn))
    · intro x hx
      obtain ⟨f,hf,_⟩ := away x hx
      obtain ⟨p,hp,q,hq,b,e⟩ := pairC hx hf
      rw [zero,add_zero] at b
      exact ⟨p,q,slotP hf.1 hp,slotP hf.1 hq,b,e⟩
    · intro x hx
      exact many (p := fun t => t+x ∈ B) (rich x hx)
    intro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact (ha x hx).2.2

  let F (x p : (ℝ × ℝ)) := t (f x p)
  have fits {x} (hx : x ∈ c ∪ d) : valid (F x) := by
    change a.image (t ∘ f x) = b.image t
    rw [← image_image,(pick _ hx).1]

  have hitC {x} (hx : x ∈ c ∪ d) {i} (hi : i ∈ c) :
      v i ∈ A.image (P (F x)) ↔ i ≠ x := by
    unfold hit at pick
    rw [mem_image, ← (pick _ hx).2 i (cl hi), (kc i (cl hi)).mp hi]
    simp only [P,A,rowCoord,F,sub_eq_iff_eq_add']

  have hitD {x} (hx : x ∈ c ∪ d) {i} (hi : i ∈ d) :
      u i / k ∈ A.image (Q (F x)) ↔ i ≠ x := by
    unfold hit at pick
    rw [mem_image, ← (pick _ hx).2 i (dl hi), (kd i (dl hi)).mp hi]
    simp only [add_zero]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    change t (f x p) / (k * s p) = u i / k ↔ _
    field_simp [kn,sn p hp]

  have coveredC {x} (hx : x ∈ c) : omC (v x) (F x) := by
    have h := mem_union_left d hx
    refine ⟨fits h,?_,fun hz => (hitC h hx).mp hz rfl,?_⟩
    · intro a ha
      obtain ⟨ne,hc⟩ := mem_erase.mp ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      exact (hitC h hi).mpr (fun e => ne (congrArg _ e))
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (hitD h hi).mpr (fun e => disjoint_left.mp cd hx (e ▸ hi))

  have coveredD {x} (hx : x ∈ d) : omD (u x / k) (F x) := by
    have h := mem_union_right c hx
    refine ⟨fits h,?_,fun hz => (hitD h hx).mp hz rfl,?_⟩
    · intro a ha
      obtain ⟨ne,hc⟩ := mem_erase.mp ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      exact (hitD h hi).mpr (fun e => ne (congrArg (fun y => u y / k) e))
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (hitC h hi).mpr (fun e => disjoint_right.mp cd hx (e ▸ hi))

  have awayF {x} (avoid : ∀ p ∈ a, t (f x p) ≠ k * s p) :
      off (F x) := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact avoid _ hi (sub_eq_zero.mp e)

  let rich : Prop := ∀ z ∈ U, 3 ≤ ((a ×ˢ b).filter fun e =>
      t e.2 = u z * s e.1 + v z).card

  have rich_rows (h : rich) (z) (hz : z ∈ U) :
      3 ≤ (a.filter fun p => u z * s p + v z ∈ b.image t).card := by
    let V := (a ×ˢ b).filter fun e => t e.2 = u z * s e.1 + v z
    have ii : Set.InjOn (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ)) ↑V := by
      intro i hi j hj eq
      obtain ⟨ii,ie⟩ := mem_filter.mp hi
      obtain ⟨jj,je⟩ := mem_filter.mp hj
      exact Prod.ext eq (ti (mem_product.mp ii).2 (mem_product.mp jj).2 (by rw [ie,je,eq]))
    have n : 3 ≤ (V.image Prod.fst).card := (h _ hz).trans_eq (card_image_iff.mpr ii).symm
    apply n.trans
    apply card_le_card
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨ii,ie⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_product.mp ii).1,mem_image.mpr ⟨i.2,(mem_product.mp ii).2,ie⟩⟩
  have richC (h : rich) :
      ∀ x ∈ C, 3 ≤ (A.filter fun p => rowCoord p + x ∈ B).card := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have n := rich_rows h i (cl hi)
    rw [(kc _ (cl hi)).mp hi] at n
    exact n

  have rich : rich := fun z hz => (dense z hz).1.trans (card_le_card inter_subset_left)
  have wide : 2 ≤ (rows.filter fun t => t + L ∈ B).card := by
    have slot (x) (hx : x ∈ d) : ∃ p ∈ A, P (F x) p = L :=
      mem_image.mp (fullP (coveredD hx).1 (coveredD hx).2.2.2).1
    choose! p hp using slot
    let T := rows.filter fun t => t+L ∈ B
    have col (x) (hx : x ∈ d) (q) (hq : q ∈ A) : f x q ∈ b := by
      rw [← (pick x (mem_union_right _ hx)).1]
      exact mem_image_of_mem _ hq
    have mapsL (x) (hx : x ∈ d) : t (f x (p x)) = rowCoord (p x) + L :=
      sub_eq_iff_eq_add'.mp (hp x hx).2
    have inside (x) (hx : x ∈ d) : rowCoord (p x) ∈ T := by
      refine mem_filter.mpr ⟨mem_image_of_mem _ (hp x hx).1,?_⟩
      rw [← mapsL x hx]
      exact mem_image_of_mem _ (col x hx _ (hp _ hx).1)
    by_contra! sm
    have same (x) (hx : x ∈ d) (y) (hy : y ∈ d) : f x (p x) = f y (p x) := by
      have eq : rowCoord (p x) = rowCoord (p y) := by
        by_contra ne
        exact (not_le_of_gt sm) (one_lt_card.mpr ⟨_,inside x hx,_,inside y hy,ne⟩)
      have e := rowInj (hp x hx).1 (hp y hy).1 eq
      apply ti (col x hx _ (hp x hx).1) (col y hy _ (hp x hx).1)
      rw [mapsL x hx,e,mapsL y hy]
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < d.card by rw [nd];decide)
    obtain ⟨z,hz,h⟩ := shared d (by simp) x hx y (mem_union_right _ hy) ne _ (hp x hx).1
      (same x hx y hy)
    unfold hit at h
    rw [same x hx z hz] at h
    exact ((pick z (mem_union_right _ hz)).2 z (dl hz)).mp ⟨_,(hp x hx).1,h⟩ rfl
  obtain ⟨E,he,law,_⟩ := cycle
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl | rfl
  · apply centreC arithmeticM (richC rich) wide
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨p,hp,e⟩ := (law i (mem_union_left _ hi)).mp hi
      exact ⟨_,coveredC hi,p,hp,sub_eq_zero.mpr e⟩
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨_,coveredD hi,awayF fun p hp e => disjoint_right.mp cd hi
      ((law _ (mem_union_right _ hi)).mpr ⟨p,hp,e⟩)⟩
  apply centreD arithmeticA (richC rich)
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨p,hp,e⟩ := (law i (mem_union_right _ hi)).mp hi
    exact ⟨_,coveredD hi,p,hp,sub_eq_zero.mpr e⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨_,coveredC hi,awayF fun p hp e => disjoint_left.mp cd hi
    ((law _ (mem_union_left _ hi)).mpr ⟨p,hp,e⟩)⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
