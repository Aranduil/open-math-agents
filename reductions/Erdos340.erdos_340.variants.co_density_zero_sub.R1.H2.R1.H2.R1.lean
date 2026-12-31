import OMAReductions.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1
import Mathlib

/-!
# Window occupancies for the Mian–Chowla difference problem

Source: https://www.erdosproblems.com/340, density-one variant.
For a finite Sidon set A the second factorial moment of the counts
in sliding windows of width h has an exact deficit. The deficit counts
ordered pairs of distinct disjoint translates among A, ..., A+(h-1).
At dyadic widths, near saturation is equivalent to the pair-count step.
The prefix invariant is also used in the sibling proof R1.H2.R1.H1.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1_H2_R1

/-- Exact deficit formula, proved below for arbitrary finite Sidon sets. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ), IsSidon (A : Set ℕ) → ∀ h : ℕ,
    let B := (A ×ˢ range h).image (fun p => p.1+p.2)
    let F := fun x => (range h).filter (fun i => ∃ a ∈ A, a+i=x)
    let hit := fun p : ℕ × ℕ => ∃ a ∈ A, ∃ b ∈ A, a+p.1=b+p.2
    h + (∑ x ∈ B, (F x).card * ((F x).card-1)) +
      ((range h).offDiag.filter (fun p => ¬hit p)).card = h*h

/-- Near saturation of window moments at powers of two. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ J : ℕ, ∀ j ≥ J, ∃ t : ℕ,
    let h := 2^j
    let A := (range t).image greedySidon
    let B := (A ×ˢ range h).image (fun p => p.1+p.2)
    let F := fun x => (range h).filter (fun i => ∃ a ∈ A, a+i=x)
    k*(h*h) ≤ k*(h + ∑ x ∈ B, (F x).card * ((F x).card-1)) + h*h

theorem H1_holds : H1 := by
  intro A sid h
  let B := (A ×ˢ range h).image (fun p => p.1+p.2)
  let F := fun x => (range h).filter (fun i => ∃ a ∈ A, a+i=x)
  let hit := fun p : ℕ × ℕ => ∃ a ∈ A, ∃ b ∈ A, a+p.1=b+p.2
  let D := (range h).offDiag
  have uniq {i j x y : ℕ} (ne : i ≠ j)
      (hx : (i,j) ∈ (F x).offDiag) (hy : (i,j) ∈ (F y).offDiag) : x = y := by
    obtain ⟨ix,jx,_⟩ := mem_offDiag.mp hx
    obtain ⟨iy,jy,_⟩ := mem_offDiag.mp hy
    obtain ⟨a,ha,hax⟩ := (mem_filter.mp ix).2
    obtain ⟨b,hb,hbx⟩ := (mem_filter.mp jx).2
    obtain ⟨c,hc,hcy⟩ := (mem_filter.mp iy).2
    obtain ⟨d,hd,hdy⟩ := (mem_filter.mp jy).2
    dsimp only at hax hbx hcy hdy
    rcases sid a ha c hc d hd b hb (by omega) with e|e <;> omega
  have fiber (p : ℕ × ℕ) (hp : p ∈ D) :
      (B.filter (fun x => p ∈ (F x).offDiag)).card = if hit p then 1 else 0 := by
    rcases p with ⟨i,j⟩
    obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp hp
    split
    next yes =>
      obtain ⟨a,ha,b,hb,eq⟩ := yes
      have witness : (i,j) ∈ (F (a+i)).offDiag := mem_offDiag.mpr
        ⟨mem_filter.mpr ⟨hi,a,ha,rfl⟩,mem_filter.mpr ⟨hj,b,hb,eq.symm⟩,ne⟩
      apply card_eq_one.mpr
      refine ⟨a+i,?_⟩
      ext x
      rw [mem_filter,mem_singleton]
      exact ⟨fun t => uniq ne t.2 witness,fun he => he.symm ▸
        (show a+i ∈ B ∧ (i,j) ∈ (F (a+i)).offDiag from
          ⟨mem_image.mpr ⟨(a,i),mem_product.mpr ⟨ha,hi⟩,rfl⟩,witness⟩)⟩
    next no =>
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨u,v,_⟩ := mem_offDiag.mp (mem_filter.mp hx).2
      obtain ⟨a,ha,ua⟩ := (mem_filter.mp u).2
      obtain ⟨b,hb,vb⟩ := (mem_filter.mp v).2
      exact no ⟨a,ha,b,hb,ua.trans vb.symm⟩
  have count : (∑ x ∈ B, (F x).card * ((F x).card-1)) = (D.filter hit).card := by
    calc
      _ = ∑ x ∈ B, (D.filter fun p => p ∈ (F x).offDiag).card := by
        apply sum_congr rfl
        intro x _
        have cut : (D.filter fun p => p ∈ (F x).offDiag) = (F x).offDiag := by
          ext p
          rw [mem_filter]
          refine and_iff_right_of_imp ?_
          intro h
          obtain ⟨u,v,ne⟩ := mem_offDiag.mp h
          exact mem_offDiag.mpr ⟨(mem_filter.mp u).1,(mem_filter.mp v).1,ne⟩
        rw [cut,offDiag_card,Nat.mul_sub_one]
      _ = ∑ p ∈ D, (B.filter fun x => p ∈ (F x).offDiag).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s:=B) (t:=D) (fun x p => p ∈ (F x).offDiag)
      _ = ∑ p ∈ D, if hit p then 1 else 0 := sum_congr rfl fiber
      _ = _ := by rw [sum_boole,Nat.cast_id]
  have size : D.card = h*h-h := by simp [D,offDiag_card]
  have split := card_filter_add_card_filter_not (s:=D) hit
  have hh : h ≤ h*h := by cases h <;> simp
  change h + (∑ x ∈ B, (F x).card * ((F x).card-1)) +
    (D.filter (fun p => ¬ hit p)).card = h*h
  omega

lemma last_mem (n : ℕ) : greedySidon n ∈ (greedySidon.aux n).1.val := by
  cases n with
  | zero => exact mem_singleton_self _
  | succ n => exact mem_union_right _ (mem_singleton_self _)

lemma increasing : StrictMono greedySidon := by
  apply strictMono_nat_of_lt_succ
  intro n
  have ne := (show (greedySidon.aux n).1.val.Nonempty from ⟨_,last_mem n⟩)
  have low := le_max' _ _ (last_mem n)
  have bound : (greedySidon.aux n).1.val.max' ne + 1 ≤ greedySidon (n+1) := by
    unfold greedySidon
    rw [greedySidon.aux]
    dsimp only
    rw [dif_pos ne]
    exact (greedySidon.go _ _ _).property.1
  exact Nat.lt_of_succ_le ((Nat.succ_le_succ low).trans bound)

lemma range_sidon : IsSidon (Set.range greedySidon) := by
  have earlier (j : ℕ) : ∀ i ≤ j, greedySidon i ∈ (greedySidon.aux j).1.val := by
    induction j with
    | zero =>
      intro i h
      rw [show i=0 by omega]
      exact last_mem 0
    | succ j ih =>
      intro i h
      rcases h.eq_or_lt with eq|lt
      · exact eq.symm ▸ last_mem (j+1)
      · exact mem_union_left _ (ih i (Nat.le_of_lt_succ lt))
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _ ⟨d,rfl⟩
  let j := max (max a b) (max c d)
  exact (greedySidon.aux j).1.property _ (earlier j a (by unfold j; omega))
    _ (earlier j b (by unfold j; omega)) _ (earlier j c (by unfold j; omega))
    _ (earlier j d (by unfold j; omega))

lemma prefix_sidon (t : ℕ) : IsSidon (↑((range t).image greedySidon) : Set ℕ) := by
  have sub : (↑((range t).image greedySidon) : Set ℕ) ⊆ Set.range greedySidon := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Set.mem_range_self _
  intro a ha b hb c hc d hd
  exact range_sidon _ (sub ha) _ (sub hb) _ (sub hc) _ (sub hd)

/-- Each missing difference in the band costs at least 2m ordered
pairs of disjoint translates as soon as h ≥ 4m. -/
lemma band_loss (m t h : ℕ) (mp : 0 < m) (width : 4*m ≤ h) :
    let A := (range t).image greedySidon
    let hit := fun p : ℕ × ℕ => ∃ a ∈ A, ∃ b ∈ A, a+p.1=b+p.2
    let P := (((range t) ×ˢ (range t)).filter (fun p : ℕ × ℕ =>
    p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 ∈ Ico m (2*m))).image
      (fun p => (greedySidon p.1, greedySidon p.2))
    (m - P.card)*(2*m) ≤ ((range h).offDiag.filter fun p => ¬hit p).card := by
  intro A hit P
  let D := P.image (fun p => p.2-p.1)
  let U := Ico m (2*m) \ D
  have sub : D ⊆ Ico m (2*m) := by
    intro d hd
    obtain ⟨_,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hq).2.2
  have lower : m-P.card ≤ U.card := by
    have hc := card_sdiff_add_card_eq_card sub
    rw [Nat.card_Ico] at hc
    have le : D.card ≤ P.card := card_image_le
    unfold U
    omega
  let f := fun p : ℕ × ℕ => (p.2,p.2+p.1)
  refine (Nat.mul_le_mul_right _ lower).trans ?_
  rw [← card_range (2*m),← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨d,i⟩ hdi
    obtain ⟨hd,hi⟩ := mem_product.mp hdi
    obtain ⟨rangeD,miss⟩ := mem_sdiff.mp hd
    obtain ⟨lo,up⟩ := mem_Ico.mp rangeD
    have ilt := mem_range.mp hi
    change (i,i+d) ∈ _
    refine mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨mem_range.mpr (by dsimp at ilt lo up ⊢; omega),
        mem_range.mpr (by dsimp at ilt lo up ⊢; omega),by dsimp at lo ⊢; omega⟩,?_⟩
    rintro ⟨a,ha,b,hb,eq⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    change greedySidon v + i = greedySidon u + (i+d) at eq
    change m ≤ d at lo
    have diff : greedySidon v - greedySidon u = d := by omega
    have uv := increasing.lt_iff_lt.mp (show greedySidon u < greedySidon v by omega)
    apply miss
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨(u,v),mem_filter.mpr
      ⟨mem_product.mpr ⟨hu,hv⟩,uv,by simpa only [diff] using rangeD⟩,rfl⟩,diff⟩
  · rintro ⟨d,i⟩ _ ⟨e,j⟩ _ eq
    simp [f] at eq
    exact Prod.ext (by dsimp; omega) eq.1

lemma moment_iff (eq : H1) :
    H2 ↔ ∀ k : ℕ, 1 ≤ k → ∃ J : ℕ, ∀ j ≥ J, ∃ t : ℕ,
      let h := 2^j
      let A := (range t).image greedySidon
      let hit := fun p : ℕ × ℕ => ∃ a ∈ A, ∃ b ∈ A, a+p.1=b+p.2
      k*((range h).offDiag.filter fun p => ¬hit p).card ≤ h*h := by
  unfold H2
  refine forall_congr' fun k => forall_congr' fun _ => exists_congr fun J =>
    forall_congr' fun j => forall_congr' fun _ => exists_congr fun t => ?_
  have size := eq _ (prefix_sidon t) (2^j)
  dsimp only at size ⊢
  have scale := congrArg (k * ·) size
  rw [mul_add] at scale
  omega

theorem main : H1 → H2 → OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1.H2 := by
  intro eq moments k hk
  obtain ⟨J,rate⟩ := (moment_iff eq).mp moments (32*k) (by omega)
  refine ⟨2^J,?_⟩
  intro m hm
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  let j := Nat.log 2 (4*m) + 1
  have ge : J ≤ j := Nat.le_succ_of_le
    ((Nat.le_log_iff_pow_le (by decide) (by omega : 4*m ≠ 0)).mpr (by omega))
  have width : 4*m ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide) (4*m)).le
  have upper : 2^j ≤ 8*m := by
    unfold j
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : 4*m ≠ 0)
    omega
  obtain ⟨t,small⟩ := rate j ge
  refine ⟨t,?_⟩
  let P := (((range t) ×ˢ (range t)).filter (fun p : ℕ × ℕ =>
    p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 ∈ Ico m (2*m))).image
      (fun p => (greedySidon p.1, greedySidon p.2))
  change k*m ≤ k*P.card + m
  have err := (Nat.mul_le_mul_left (32*k) (band_loss m t (2^j) mp width)).trans
    (small.trans (Nat.mul_le_mul upper upper))
  change 32*k*((m-P.card)*(2*m)) ≤ 8*m*(8*m) at err
  have cost : k*(m-P.card) ≤ m := by
    apply le_of_mul_le_mul_left _ (show 0 < 64*m by positivity)
    linarith only [err]
  rw [Nat.mul_sub] at cost
  omega

/-- Simultaneously realize every represented positive difference
below h in a single finite prefix. No growth bound on t is used. -/
lemma capture (h : ℕ) : ∃ t : ℕ, ∀ d ∈ Ico 1 h,
    (∃ i s : ℕ, 1 ≤ s ∧ greedySidon (i+s) = greedySidon i+d) →
    ∃ a ∈ (range t).image greedySidon, ∃ b ∈ (range t).image greedySidon, a=b+d := by
  let R := (Ico 1 h).filter fun d => ∃ i s : ℕ, 1 ≤ s ∧ greedySidon (i+s)=greedySidon i+d
  have get (d : ℕ) (hd : d ∈ R) := (mem_filter.mp hd).2
  choose! i s _ eq using get
  let M := R.sup fun d => i d + s d
  refine ⟨M+1,?_⟩
  intro d hd good
  have hr : d ∈ R := mem_filter.mpr ⟨hd,good⟩
  have bound : i d + s d ≤ M := le_sup (f:=fun d => i d + s d) hr
  exact ⟨_,mem_image.mpr ⟨i d+s d,mem_range.mpr (by omega),rfl⟩,
    _,mem_image.mpr ⟨i d,mem_range.mpr (by omega),rfl⟩,eq d hr⟩

/-- The moment condition is necessary as well. This direction uses
the parent reduction to pass from band counts to the global deficit. -/
theorem converse
    (bands : OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1.H2) : H2 := by
  apply (moment_iff H1_holds).mpr
  intro k hk
  have density := OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1.main
    range_sidon bands
  obtain ⟨N,small⟩ := density (2*k) (by omega)
  refine ⟨N,?_⟩
  intro j hj
  let h := 2^j
  have size : N ≤ h := hj.trans (Nat.lt_two_pow_self).le
  obtain ⟨t,takes⟩ := capture h
  refine ⟨t,?_⟩
  let A := (range t).image greedySidon
  let hit := fun p : ℕ × ℕ => ∃ a ∈ A, ∃ b ∈ A, a+p.1=b+p.2
  let D := (range h).offDiag.filter (fun p => ¬hit p)
  let U := (Ico 1 h).filter fun d =>
    ∀ i s : ℕ, 1 ≤ s → greedySidon (i+s) ≠ greedySidon i+d
  let B := U ×ˢ range h
  let f := fun r : ℕ × ℕ => (r.2,r.2+r.1)
  let g := fun r : ℕ × ℕ => (r.2+r.1,r.2)
  have miss (i l : ℕ) (lt : i < l) (lh : l < h) (no : ¬hit (i,l)) : (l-i,i) ∈ B := by
    have hd : l-i ∈ Ico 1 h := mem_Ico.mpr ⟨by omega,by omega⟩
    refine mem_product.mpr ⟨mem_filter.mpr ⟨hd,?_⟩,mem_range.mpr (by omega)⟩
    intro u s hs eq
    obtain ⟨a,ha,b,hb,ab⟩ := takes _ hd ⟨u,s,hs,eq⟩
    exact no ⟨a,ha,b,hb,by dsimp; omega⟩
  have sub : D ⊆ B.image f ∪ B.image g := by
    rintro ⟨i,l⟩ hpair
    obtain ⟨edge,no⟩ := mem_filter.mp hpair
    obtain ⟨hi,hl,ne⟩ := mem_offDiag.mp edge
    rcases lt_or_gt_of_ne (show i ≠ l from ne) with lt|lt
    · exact mem_union_left _ (mem_image.mpr ⟨(l-i,i),miss i l lt (mem_range.mp hl) no,
        by simp [f,Nat.add_sub_of_le lt.le]⟩)
    · have rev : ¬hit (l,i) := by
        rintro ⟨a,ha,b,hb,eq⟩
        exact no ⟨b,hb,a,ha,eq.symm⟩
      exact mem_union_right _ (mem_image.mpr ⟨(i-l,l),miss l i lt (mem_range.mp hi) rev,
        by simp [g,Nat.add_sub_of_le lt.le]⟩)
  have ub : D.card ≤ B.card+B.card :=
    ((card_le_card sub).trans (card_union_le _ _)).trans (add_le_add card_image_le card_image_le)
  have gap : 2*k*U.card ≤ h := small _ size
  change k*D.card ≤ h*h
  have both := Nat.mul_le_mul_left k ub
  unfold B at both
  rw [card_product,card_range] at both
  linarith only [both,Nat.mul_le_mul_right h gap]

end OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1_H2_R1
