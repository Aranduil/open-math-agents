import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Source: the reconstruction criterion suggested in the parent reduction.
-- Recover the indegree histogram by double-counting vertex appearances.
-- A discrepancy at degree zero forces an impossible discrepancy at degree two.
-- Then every isomorphism of source-deleted cards extends to the full graph.
open OMA.S_mo_105613
namespace GapDeck
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (A : Fin n → Fin n → Prop)

def ind (P : Prop) : ℕ := if P then 1 else 0
def deg (x : Fin n) := ∑ u, ind (A u x)
def rest (v x : Fin n) := ∑ u, if u = v then 0 else ind (A u x)
def hist (k : ℕ) := ∑ x, ind (deg A x = k)
def entry (k : ℕ) (v x : Fin n) := if x = v then 0 else ind (rest A v x = k)
def total (k : ℕ) := ∑ v, ∑ x, entry A k v x

lemma restore (v x : Fin n) : rest A v x + ind (A v x) = deg A x := by
  have E : ind (A v x) = ∑ u, if u = v then ind (A u x) else 0 := by simp
  unfold rest deg
  rw [E, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by by_cases h : u = v <;> simp [h]

lemma count (irr : ∀ x, ¬ A x x) (k : ℕ) :
    total A k + (k+1)*hist A k = n*hist A k + (k+1)*hist A (k+1) := by
  have point (x v : Fin n) :
      entry A k v x + (ind (v=x) + ind (A v x))*ind (deg A x=k) =
      ind (deg A x=k) + ind (A v x)*ind (deg A x=k+1) := by
    have H := restore A v x
    by_cases h : x = v
    · subst v; simp [entry,ind,irr]
    by_cases g : A v x
    · simp [ind,g] at H
      simp only [entry,if_neg h,ind,if_neg (Ne.symm h),if_pos g,zero_add,one_mul]
      split_ifs <;> omega
    · simp [ind,g] at H
      simp [entry,ind,h,Ne.symm h,g,H]
  unfold total hist
  rw [sum_comm,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have S := sum_congr (s₁ := univ) rfl (fun v _ => point x v)
  have one : ∑ v, ind (v=x) = 1 := by
    have eq (v : Fin n) : ind (v=x) = if v=x then 1 else 0 := by
      by_cases h : v=x <;> simp [ind,h]
    simp [eq]
  have eg : ∑ v, ind (A v x) = deg A x := rfl
  simp only [sum_add_distrib,← sum_mul,one,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,eg] at S
  by_cases h : deg A x = k
  · simpa [ind,h,add_comm] using S
  by_cases g : deg A x = k+1
  · simpa [ind,g] using S
  simpa [ind,h,g] using S
variable {A} {B : Fin n → Fin n → Prop}

lemma liftCard (v w : Fin n) (h : Isomorphic (deleteVertex A v) (deleteVertex B w)) :
    ∃ e : Equiv.Perm (Fin n), e v = w ∧
      (∀ x y, x ≠ v → y ≠ v → (A x y ↔ B (e x) (e y))) ∧
      ∀ x, x ≠ v → rest A v x = rest B w (e x) := by
  obtain ⟨p,hp⟩ := h
  let e := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr p).trans (Equiv.optionSubtypeNe w))
  have ev : e v = w := by simp [e]
  have iso (x y) (hx : x ≠ v) (hy : y ≠ v) : A x y ↔ B (e x) (e y) := by
    simpa [deleteVertex,e,Equiv.optionSubtypeNe_symm_of_ne hx,
      Equiv.optionSubtypeNe_symm_of_ne hy] using hp ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨e,ev,iso,fun x hx => ?_⟩
  unfold rest
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u = v
  · simp [hu,ev]
  have ne : e u ≠ w := ev ▸ e.injective.ne hu
  simp [hu,ne,iso u x hu hx]

lemma total_eq (hd : HaveSameDeck A B) (k : ℕ) : total A k = total B k := by
  obtain ⟨f,hf⟩ := hd
  unfold total
  conv_rhs => rw [← Equiv.sum_comp f]
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨e,ev,_,he⟩ := liftCard v (f v) (hf v)
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = v
  · simp [entry,hx,ev]
  have ne : e x ≠ f v := ev ▸ e.injective.ne hx
  simp [entry,hx,ne,he x hx]

lemma hist_card (k : ℕ) : hist A k = #{x | deg A x = k} := by
  classical
  have eq (x : Fin n) : ind (deg A x=k) = if deg A x=k then 1 else 0 := by
    by_cases h : deg A x=k <;> simp [ind,h]
  simp [hist,eq]

private lemma numeric (n a b c d e f : ℕ) (hn : 5 ≤ n)
    (h0 : a+n*d+e=d+n*a+b) (h1 : 2*b+n*e+2*f=2*e+n*b+2*c) (hc : c ≤ n) : a ≤ d := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  by_contra! h
  have L : b+(t+4) ≤ e := by
    linarith only [h0,Nat.mul_le_mul_left (t+4) (show d+1 ≤ a from h)]
  linarith only [h1,hc,Nat.mul_le_mul_left (t+3) L,Nat.zero_le f,Nat.zero_le t,Nat.zero_le (t*t)]

lemma hist_eq (hn : 5 ≤ n) (ia : ∀ x, ¬ A x x) (ib : ∀ x, ¬ B x x)
    (hd : HaveSameDeck A B) (k : ℕ) : hist A k = hist B k := by
  have H (i : ℕ) : (i+1)*hist A i + n*hist B i + (i+1)*hist B (i+1) =
      (i+1)*hist B i + n*hist A i + (i+1)*hist A (i+1) := by
    linarith only [count A ia i,count B ib i,total_eq hd i]
  have bound (G : Fin n → Fin n → Prop) : hist G 2 ≤ n := by
    rw [hist_card]
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  induction k with
  | zero =>
    apply Nat.le_antisymm
    · exact numeric n _ (hist A 1) _ _ (hist B 1) (hist B 2) hn
        (by simpa using H 0) (by simpa using H 1) (bound A)
    · exact numeric n _ (hist B 1) _ _ (hist A 1) (hist A 2) hn
        (by simpa using (H 0).symm) (by simpa using (H 1).symm) (bound B)
  | succ k ih =>
    have hk := H k
    rw [ih] at hk
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
    linarith only [hk]

lemma card_deg (x : Fin n) : Nat.card {u // A u x} = deg A x := by
  classical
  have eq (u : Fin n) : ind (A u x) = if A u x then 1 else 0 := by
    by_cases h : A u x <;> simp [ind,h]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [deg,eq]

lemma recover (hn : 5 ≤ n) (ia : ∀ x, ¬ A x x) (ib : ∀ x, ¬ B x x)
    (gap : ∀ x y, deg A x ≠ deg A y + 1) (hd : HaveSameDeck A B)
    (v : Fin n) (src : ∀ x, ¬ A x v) : Isomorphic A B := by
  have H := hist_eq hn ia ib hd
  obtain ⟨f,hf⟩ := hd
  obtain ⟨e,ev,iso,he⟩ := liftCard v (f v) (hf v)
  have same (x : Fin n) (hx : x ≠ v) : deg A x = deg B (e x) ∧ (A v x ↔ B (e v) (e x)) := by
    have pos : 0 < hist A (deg B (e x)) := by
      rw [H,hist_card]
      exact card_pos.mpr ⟨e x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rw [hist_card] at pos
    obtain ⟨y,hy⟩ := card_pos.mp pos
    have dy := (mem_filter.mp hy).2
    have h := restore A v x
    rw [he x hx] at h
    have b := restore B (f v) (e x)
    have g := gap x y
    have j := gap y x
    rw [ev]
    unfold ind at h b
    by_cases a : A v x <;> by_cases c : B (f v) (e x) <;> simp [a,c] at h b ⊢ <;> omega
  have av : deg A v = 0 := by simp [deg,ind,src]
  have bw : deg B (e v) = 0 := by
    have z := H 0
    unfold hist at z
    conv_rhs at z => rw [← Equiv.sum_comp e]
    rw [← sum_erase_add _ _ (mem_univ v),← sum_erase_add univ (fun x => ind (deg B (e x)=0))
      (mem_univ v)] at z
    have E : ∑ x ∈ univ.erase v, ind (deg A x=0) =
        ∑ x ∈ univ.erase v, ind (deg B (e x)=0) := by
      exact sum_congr rfl fun x hx => by rw [(same x (mem_erase.mp hx).1).1]
    rw [E, av] at z
    have Z := Nat.add_left_cancel z
    by_contra hnz
    simp [ind,hnz] at Z
  have sink (x) : ¬ B x (e v) := by
    intro h
    have l : ind (B x (e v)) ≤ deg B (e v) :=
      by
        unfold deg
        rw [← sum_erase_add _ _ (mem_univ x)]
        exact Nat.le_add_left _ _
    simp [ind,h,bw] at l
  refine ⟨e,fun x y => ?_⟩
  by_cases hy : y=v
  · simp [hy,src,sink]
  by_cases hx : x=v
  · subst x; exact (same y hy).2
  exact iso x y hx hy

lemma terminal (hn : 5 ≤ n) (ha : WellFounded A) : ∃ v, ∀ x, ¬ A v x := by
  classical
  let pred (v : Fin n) := univ.filter (fun x => Relation.TransGen A x v)
  obtain ⟨v,_,hm⟩ := exists_max_image univ (fun v => (pred v).card)
    ⟨⟨0,by omega⟩,mem_univ _⟩
  refine ⟨v,fun x h => ?_⟩
  apply (hm x (mem_univ x)).not_gt
  apply card_lt_card
  constructor
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.tail h⟩
  · intro sub
    have hv : v ∈ pred x := mem_filter.mpr ⟨mem_univ _,.single h⟩
    exact ha.transGen.irrefl.irrefl v (mem_filter.mp (sub hv)).2

end
end GapDeck
open GapDeck

theorem OMA.solution : OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn A B ha hb gap hd
  rcases gap with h | h
  · obtain ⟨v,_,hv⟩ := ha.has_min Set.univ ⟨⟨0,by omega⟩,trivial⟩
    exact recover hn ha.irrefl.irrefl hb.irrefl.irrefl
      (fun x y => by simpa only [card_deg] using h x y) hd v (fun x => hv x trivial)
  · obtain ⟨v,hv⟩ := terminal hn ha
    let C := fun x y => A y x
    let D := fun x y => B y x
    have hd' : HaveSameDeck C D := by
      obtain ⟨f,hf⟩ := hd
      refine ⟨f,fun x => ?_⟩
      obtain ⟨e,he⟩ := hf x
      exact ⟨e,fun u w => he w u⟩
    have g (x y) : deg C x ≠ deg C y + 1 := by
      rw [← card_deg,← card_deg]
      exact h x y
    obtain ⟨e,he⟩ := recover hn (A := C) (B := D) ha.irrefl.irrefl hb.irrefl.irrefl g hd' v hv
    exact ⟨e,fun u w => he w u⟩

