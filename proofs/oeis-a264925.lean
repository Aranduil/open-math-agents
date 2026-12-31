import OMAStatements.S_oeis_a264925
import Mathlib
import Mathlib.RingTheory.PowerSeries.Expand
open PowerSeries

open OMA.S_oeis_a264925

namespace OMA.S_oeis_a264925.Proof

/-- Partitions of `n` using only parts from a finite set `S` with positive weights `w`. -/
private structure SupportedPart {α : Type*} (S : Finset α) (w : α → ℕ) (n : ℕ) where
  parts : Multiset α
  mem_S : ∀ x ∈ parts, x ∈ S
  sum_w : (parts.map w).sum = n

private lemma SupportedPart.ext' {α : Type*} {S : Finset α} {w : α → ℕ} {n : ℕ}
    {P Q : SupportedPart S w n} (h : P.parts = Q.parts) : P = Q := by
  cases P; cases Q; simp only [SupportedPart.mk.injEq]; exact h

private lemma finite_supportedPart {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℕ)
    (hw : ∀ x ∈ S, 1 ≤ w x) (n : ℕ) : Finite (SupportedPart S w n) := by
  have hinj : Function.Injective (fun (P : SupportedPart S w n) (x : ↥S) =>
      (⟨P.parts.count x.1, Nat.lt_succ_of_le (by
        have hle : Multiset.replicate (P.parts.count x.1) x.1 ≤ P.parts :=
          Multiset.le_count_iff_replicate_le.mp le_rfl
        have hadd := congrArg (fun M => (M.map w).sum) (Multiset.sub_add_cancel hle)
        rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
          smul_eq_mul, P.sum_w] at hadd
        have hwx := hw x.1 x.2
        have hmul : P.parts.count x.1 ≤ P.parts.count x.1 * w x.1 := Nat.le_mul_of_pos_right _ hwx
        omega)⟩ : Fin (n + 1))) := by
    intro P Q h
    apply SupportedPart.ext'
    rw [Multiset.ext]
    intro a
    by_cases ha : a ∈ S
    · exact congrArg Fin.val (congrFun h ⟨a, ha⟩)
    · have hP : P.parts.count a = 0 := Multiset.count_eq_zero.mpr fun hm => ha (P.mem_S a hm)
      have hQ : Q.parts.count a = 0 := Multiset.count_eq_zero.mpr fun hm => ha (Q.mem_S a hm)
      rw [hP, hQ]
  exact Finite.of_injective _ hinj

private noncomputable def genSeries {α : Type*} (S : Finset α) (w : α → ℕ) : PowerSeries ℤ :=
  mk fun n => (Nat.card (SupportedPart S w n) : ℤ)

open PowerSeries Finset

-- Split according to whether the distinguished part is present. In the
-- positive case erase just one copy, keeping the enlarged alphabet.
private lemma euler {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℕ)
    (hw : ∀ x ∈ S, 1 ≤ w x) :
    (∏ x ∈ S, (1 - X ^ w x : ℤ⟦X⟧)) * genSeries S w = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,one_mul]
    ext n
    have z (p : SupportedPart (∅ : Finset α) w n) : p.parts = 0 := by
      ext a; simp only [Multiset.count_zero]
      exact Multiset.count_eq_zero.mpr fun h => notMem_empty _ (p.mem_S a h)
    rw [genSeries,coeff_mk,coeff_one]
    cases n with
    | zero =>
      let : Unique (SupportedPart (∅ : Finset α) w 0) :=
        ⟨⟨⟨0,by simp,by simp⟩⟩,fun p => SupportedPart.ext' (z p)⟩
      simp
    | succ n =>
      have : IsEmpty (SupportedPart (∅ : Finset α) w (n+1)) :=
        ⟨fun p => by simpa [z p] using p.sum_w⟩
      simp
  | @insert a S ha ih =>
    rw [prod_insert ha,mul_comm _ (∏ x ∈ S, _),mul_assoc]
    refine Eq.trans (congrArg (_ * ·) ?_) (ih fun x hx => hw x (by simp [hx]))
    ext n
    rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',genSeries,genSeries,coeff_mk,coeff_mk,coeff_mk]
    let P := SupportedPart (insert a S) w n
    let Q (p : P) := a ∈ p.parts
    let : Finite P := finite_supportedPart _ w hw n
    let e : {p : P // ¬Q p} ≃ SupportedPart S w n :=
      { toFun := fun p => ⟨p.val.parts,fun x h => (mem_insert.mp (p.val.mem_S x h)).resolve_left
          (by rintro rfl;exact p.property h),p.val.sum_w⟩
        invFun := fun p => ⟨⟨p.parts,fun x h => mem_insert_of_mem (p.mem_S x h),p.sum_w⟩,
          fun h => ha (p.mem_S a h)⟩
        left_inv := fun p => Subtype.ext (SupportedPart.ext' rfl)
        right_inv := fun p => SupportedPart.ext' rfl }
    have r : Nat.card P = Nat.card {p : P // Q p} + Nat.card (SupportedPart S w n) := by
      rw [← Nat.card_congr e,← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl Q).symm
    rw [r,Nat.cast_add]
    by_cases h : w a ≤ n
    · let f : {p : P // Q p} ≃ SupportedPart (insert a S) w (n-w a) :=
        { toFun := fun p => ⟨p.val.parts.erase a,fun x hx =>
            p.val.mem_S x (Multiset.mem_of_mem_erase hx),by
              have g : (Multiset.map w (a ::ₘ p.val.parts.erase a)).sum = n := by
                rw [Multiset.cons_erase p.property,p.val.sum_w]
              rw [Multiset.map_cons,Multiset.sum_cons] at g
              omega⟩
          invFun := fun p => ⟨⟨a ::ₘ p.parts,by
            intro x hx
            rcases Multiset.mem_cons.mp hx with rfl|hx
            · simp
            exact p.mem_S _ hx,by rw [Multiset.map_cons,Multiset.sum_cons,p.sum_w];omega⟩,
            Multiset.mem_cons_self _ _⟩
          left_inv := fun p => Subtype.ext (SupportedPart.ext' (Multiset.cons_erase p.property))
          right_inv := fun p => SupportedPart.ext' (Multiset.erase_cons_head _ _) }
      rw [Nat.card_congr f,if_pos h]; ring
    have : IsEmpty {p : P // Q p} := ⟨fun p => h (by
      rw [← p.val.sum_w]
      exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem w p.property))⟩
    simp [h]

private lemma binomExp_eq_choose (k : ℕ) :
    binomExp k = Nat.choose (k + 4) 4 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [binomExp, Nat.descFactorial_succ, Nat.add_sub_assoc, Nat.factorial]
  congr 1
  ring

-- Removing one of each color identifies these tuples with multisets
-- of k colors. The tuple is recovered from the multiplicities.
private noncomputable def block (k : ℕ) : Finset ColorTuple :=
  (piAntidiag (univ : Finset (Fin 5)) k).image fun f i => f i+1

private lemma mem (c) (k) :
    c ∈ block k ↔ (∀ i, 1 ≤ c i) ∧ tupleSize c = k+5 := by
  simp only [block,mem_image,mem_piAntidiag,mem_univ,implies_true,and_true]
  constructor
  · rintro ⟨f,h,rfl⟩
    simp [tupleSize,sum_add_distrib,h]
  rintro ⟨p,h⟩
  have e : (fun i => c i-1+1) = c := funext fun i => Nat.sub_add_cancel (p i)
  refine ⟨fun i => c i-1,?_,e⟩
  have g := congrArg (fun f : ColorTuple => ∑ i, f i) e
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at g
  unfold tupleSize at h; omega

private lemma size (k) : #(block k) = binomExp k := by
  have inj : Function.Injective (fun (f : ColorTuple) i => f i+1) :=
    fun _ _ h => funext fun i => Nat.add_right_cancel (congrFun h i)
  rw [block,card_image_of_injective _ inj,← map_sym_eq_piAntidiag,
    card_map,sym_univ,card_univ,Sym.card_sym_eq_choose,Fintype.card_fin,binomExp_eq_choose]
  rw [show 5+k-1=k+4 by omega,Nat.choose_symm_add]

private lemma result (n) : a n = (Nat.card (FiveColorPartition n) : ℤ) := by
  let S := (range (n+1)).biUnion block
  have m (c) : c ∈ S ↔ (∀ i, 1 ≤ c i) ∧ tupleSize c ≤ n+5 := by
    simp only [S,mem_biUnion,mem_range,mem]
    constructor
    · rintro ⟨k,h,p,q⟩; exact ⟨p,by omega⟩
    rintro ⟨p,q⟩
    have h : 5 ≤ tupleSize c := by simpa [tupleSize] using sum_le_sum (s := univ) (fun i _ => p i)
    exact ⟨tupleSize c-5,by omega,p,by omega⟩
  have dis : Set.PairwiseDisjoint (↑(range (n+1))) block := by
    intro k _ j _ ne
    rw [Function.onFun,disjoint_left]
    intro c p q
    exact ne (Nat.add_right_cancel (((mem c k).mp p).2.symm.trans ((mem c j).mp q).2))
  have prod : (∏ c ∈ S, (1-X^tupleSize c : ℤ⟦X⟧)) = denomProd (n+1) := by
    rw [show S = (range (n+1)).biUnion block from rfl,prod_biUnion dis,denomProd]
    refine prod_congr rfl fun k _ => ?_
    rw [← size,← prod_const]
    exact prod_congr rfl fun c h => by rw [((mem c k).mp h).2]
  have eq := euler S tupleSize (by
    intro c hc
    have p := ((m c).mp hc).1
    exact (p 0).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)))
  rw [prod] at eq
  have inv : Ring.inverse (denomProd (n+1)) = genSeries S tupleSize := by
    have u : IsUnit (denomProd (n+1)) := isUnit_of_dvd_one ⟨_,eq.symm⟩
    simpa using congrArg (Ring.inverse (denomProd (n+1)) * ·) eq.symm |>.trans
      (Ring.inverse_mul_cancel_left _ _ u)
  rw [a,inv,genSeries,coeff_mk]
  exact congrArg Nat.cast (Nat.card_congr
    { toFun := fun p => ⟨p.parts,fun c h => ((m c).mp (p.mem_S c h)).1,p.sum_w⟩
      invFun := fun p => ⟨p.parts,fun c h => (m c).mpr ⟨p.parts_pos c h,by
        have r : tupleSize c ≤ n := by
          rw [← p.parts_sum]; exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ h)
        omega⟩,p.parts_sum⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } : _ = _)

end OMA.S_oeis_a264925.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a264925.main := OMA.S_oeis_a264925.Proof.result
