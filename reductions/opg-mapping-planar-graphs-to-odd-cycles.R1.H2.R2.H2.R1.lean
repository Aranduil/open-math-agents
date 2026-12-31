import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2

-- Reduction opg-mapping-planar-graphs-to-odd-cycles.R1.H2.R2.H2.R1 of step opg-mapping-planar-graphs-to-odd-cycles.R1.H2.R2.H2
-- Credit: @Falcury

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2_H2_R1

open Finset SimpleGraph OMA.S_opg_mapping_planar_graphs_to_odd_cycles
open OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2

/- The drawing lemma. Contract a single edge of a planar simple graph.
The quotient support may have additional edges. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : SimpleGraph (Fin n)) (x y : Fin n), IsPlanar D → D.Adj x y →
    ∃ (d : ℕ) (E : SimpleGraph (Fin d)) (p : Fin n → Fin d),
      d < n ∧ IsPlanar E ∧ Function.Surjective p ∧ p x = p y ∧
      (∀ a b, p a = p b → a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧
      ∀ a b, D.Adj a b → p a = p b ∨ E.Adj (p a) (p b)

/- Only the sparse multiplicity range, with at least eight odd vertices.
Seek signs on individual edges giving zero imbalance modulo 2k+1. -/
def H2 : Prop :=
  ∀ (k n m : ℕ), 2 ≤ k → ∀ (D : SimpleGraph (Fin n)) (l r : Fin m → Fin n),
    IsPlanar D → (∀ e, l e = r e ∨ D.Adj (l e) (r e)) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4*k ≤ ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1) →
    (∀ x y : Fin n, x ≠ y →
      (univ.filter fun e => (l e = x ∧ r e = y) ∨ (l e = y ∧ r e = x)).card < 2*k) →
    let deg (v : Fin n) : ℕ := ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ)
    8 ≤ (univ.filter fun v => Odd (deg v)).card →
    ∃ w : Fin m → ℤ, (∀ e, w e = 1 ∨ w e = -1) ∧ ∀ v, (↑(2*k+1 : ℕ) : ℤ) ∣
      ∑ e, ((if l e = v then w e else 0) - (if r e = v then w e else 0))

variable {n m k : ℕ}

-- Min cuts isolating two odd vertices force a matching.
lemma rigid (O : Finset (Fin n)) (six : O.card = 6)
    (cut : Finset (Fin n) → ℕ)
    (conn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4*k ≤ cut S)
    (par : ∀ S, Even (cut S) ↔ Even (O ∩ S).card)
    (sub : ∀ S T, cut (S ∩ T) + cut (S ∪ T) ≤ cut S + cut T)
    {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c)
    {S T : Finset (Fin n)} (hs : O ∩ S = {a,b}) (ht : O ∩ T = {a,c})
    (s : cut S = 4*k) (t : cut T = 4*k) : b = c := by
  by_contra bc
  have i : O ∩ (S ∩ T) = {a} := by
    have e : O ∩ (S ∩ T) = (O ∩ S) ∩ (O ∩ T) := by ext x; simp; tauto
    rw [e,hs,ht]
    ext x; simp; grind
  have u : O ∩ (S ∪ T) = {a,b,c} := by
    rw [inter_union_distrib_left,hs,ht]
    ext x; simp
  have it : S ∩ T ≠ univ := by
    intro e; rw [e,inter_univ] at i
    rw [i,card_singleton] at six
    omega
  have ut : S ∪ T ≠ univ := by
    intro e; rw [e,inter_univ] at u
    rw [u] at six
    simp [ab,ac,bc] at six
  have m : a ∈ S ∩ T := (mem_inter.mp (show a ∈ O ∩ (S ∩ T) by simp [i])).2
  have l := conn (S ∩ T) ⟨a,m⟩ it
  have r := conn (S ∪ T) ⟨a,mem_union_left _ (mem_inter.mp m).1⟩ ut
  have h := sub S T
  have e := par (S ∩ T)
  rw [i, card_singleton, Nat.even_iff, Nat.even_iff] at e
  omega

lemma takeTwo (R : Fin n → Fin n → Prop)
    (unique : ∀ x y z, x ≠ y → x ≠ z → R x y → R x z → y = z)
    (sym : ∀ x y, R x y → R y x)
    (O : Finset (Fin n)) (size : 2 ≤ O.card) :
    ∃ a b : Fin n, ∃ U : Finset (Fin n),
      O = insert a (insert b U) ∧ a ≠ b ∧ a ∉ U ∧ b ∉ U ∧
      (∀ x ∈ U, ¬R a x ∧ ¬R b x) := by
  have ex : ∃ a ∈ O, ∃ b ∈ O, a ≠ b ∧
      ∀ x ∈ O, x ≠ a → x ≠ b → ¬R a x ∧ ¬R b x := by
    by_cases h : ∃ a ∈ O, ∃ b ∈ O, a ≠ b ∧ R a b
    · obtain ⟨a,ha,b,hb,ab,hr⟩ := h
      exact ⟨a,ha,b,hb,ab,fun x _ xa xb =>
        ⟨fun hx => xb (unique a x b xa.symm ab hx hr),
         fun hx => xa (unique b x a xb.symm ab.symm hx (sym _ _ hr))⟩⟩
    obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp size
    exact ⟨a,ha,b,hb,ab,fun x hx xa xb =>
      ⟨fun y => h ⟨a,ha,x,hx,xa.symm,y⟩,fun y => h ⟨b,hb,x,hx,xb.symm,y⟩⟩⟩
  obtain ⟨a,ha,b,hb,ab,h⟩ := ex
  refine ⟨a,b,(O.erase a).erase b,?_,ab,by simp,by simp,?_⟩
  · rw [insert_erase (mem_erase.mpr ⟨ab.symm,hb⟩),insert_erase ha]
  · intro x hx
    simp only [mem_erase] at hx
    exact h x hx.2.2 hx.2.1 hx.1


-- The six terminal codes are even words of length four. Every edge costs at
-- least one bit for each terminal cell whose boundary it crosses.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma bitCost (a b c d e f g h : Bool) :
    let x := (a,b,c,d)
    let y := (e,f,g,h)
    (if x = (true,true,true,true) ↔ y = (true,true,true,true) then 0 else 1 : ℕ) +
    (if x = (false,false,false,false) ↔ y = (false,false,false,false) then 0 else 1 : ℕ) +
    (if x = (true,true,false,false) ↔ y = (true,true,false,false) then 0 else 1 : ℕ) +
    (if x = (false,false,true,true) ↔ y = (false,false,true,true) then 0 else 1 : ℕ) +
    (if x = (true,false,true,false) ↔ y = (true,false,true,false) then 0 else 1 : ℕ) +
    (if x = (false,true,false,true) ↔ y = (false,true,false,true) then 0 else 1 : ℕ) ≤
    (if a = e then 0 else 1 : ℕ) + (if b = f then 0 else 1 : ℕ) + (if c = g then 0 else 1 : ℕ) + (if d = h then 0 else 1 : ℕ) := by
  decide +revert +kernel

lemma pack (l r : Fin m → Fin n) (cut : Finset (Fin n) → ℕ)
    (hc : ∀ S, cut S = ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1)
    (A B C D : Finset (Fin n)) :
    let code := fun v : Fin n => (decide (v ∈ A), decide (v ∈ B), decide (v ∈ C), decide (v ∈ D))
    let cell := fun x => univ.filter (fun v => code v = x)
    cut (cell (true,true,true,true)) +
    cut (cell (false,false,false,false)) +
    cut (cell (true,true,false,false)) +
    cut (cell (false,false,true,true)) +
    cut (cell (true,false,true,false)) +
    cut (cell (false,true,false,true)) ≤
      cut A + cut B + cut C + cut D := by
  intro code cell
  simp only [hc, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h := bitCost (decide (l e ∈ A)) (decide (l e ∈ B)) (decide (l e ∈ C))
    (decide (l e ∈ D)) (decide (r e ∈ A)) (decide (r e ∈ B))
    (decide (r e ∈ C)) (decide (r e ∈ D))
  simpa only [cell,code,mem_filter,mem_univ,true_and,decide_eq_decide] using h


set_option maxHeartbeats 2400000 in
lemma crowded (l r : Fin m → Fin n) (cut : Finset (Fin n) → ℕ)
    (hc : ∀ S, cut S = ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1)
    (conn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4*k ≤ cut S)
    (O : Finset (Fin n)) (six : O.card = 6)
    (par : ∀ S, Even (cut S) ↔ Even (O ∩ S).card)
    (a b c d e f : Fin n) (hO : O = {a,b,c,d,e,f})
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f) (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f) (cd : c ≠ d) (ce : c ≠ e) (cf : c ≠ f) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (A B C D : Finset (Fin n))
    (hA : O ∩ A = {a,c,e}) (hB : O ∩ B = {a,c,f}) (hC : O ∩ C = {a,d,e}) (hD : O ∩ D = {a,d,f}) :
    6 * (4*k+1) ≤ cut A + cut B + cut C + cut D := by
  let code := fun v : Fin n => (decide (v ∈ A), decide (v ∈ B), decide (v ∈ C), decide (v ∈ D))
  let cell := fun x => univ.filter (fun v => code v = x)
  have pay {x} {v : Fin n} (one : O ∩ cell x = {v}) : 4*k+1 ≤ cut (cell x) := by
    have mem : v ∈ cell x := (mem_inter.mp (show v ∈ O ∩ cell x by simp [one])).2
    have h := conn (cell x) ⟨v,mem⟩ (by
      intro hi
      rw [hi,inter_univ] at one
      rw [one,card_singleton] at six
      omega)
    have q := par (cell x)
    rw [one,card_singleton,Nat.even_iff,Nat.even_iff] at q
    omega
  have lab (v : Fin n) (hv : v ∈ O) : code v =
      (decide (v ∈ ({a,c,e} : Finset _)), decide (v ∈ ({a,c,f} : Finset _)),
       decide (v ∈ ({a,d,e} : Finset _)), decide (v ∈ ({a,d,f} : Finset _))) := by
    rw [← hA, ← hB, ← hC, ← hD]
    simp [code,hv]
  have cover (x) : O ∩ cell x = O.filter (fun v =>
      (decide (v ∈ ({a,c,e} : Finset _)), decide (v ∈ ({a,c,f} : Finset _)),
       decide (v ∈ ({a,d,e} : Finset _)), decide (v ∈ ({a,d,f} : Finset _))) = x) := by
    ext v
    by_cases h : v ∈ O <;> simp [cell,h,lab v]
  have ha : 4*k+1 ≤ cut (cell (true,true,true,true)) := by
    apply pay (v := a)
    rw [cover,hO]
    ext v
    simp
    grind
  have hb : 4*k+1 ≤ cut (cell (false,false,false,false)) := by
    apply pay (v := b)
    rw [cover,hO]
    ext v
    simp
    grind
  have hcc : 4*k+1 ≤ cut (cell (true,true,false,false)) := by
    apply pay (v := c)
    rw [cover,hO]
    ext v
    simp
    grind
  have hd : 4*k+1 ≤ cut (cell (false,false,true,true)) := by
    apply pay (v := d)
    rw [cover,hO]
    ext v
    simp
    grind
  have he : 4*k+1 ≤ cut (cell (true,false,true,false)) := by
    apply pay (v := e)
    rw [cover,hO]
    ext v
    simp
    grind
  have hf : 4*k+1 ≤ cut (cell (false,true,false,true)) := by
    apply pay (v := f)
    rw [cover,hO]
    ext v
    simp
    grind
  have pk := pack l r cut hc A B C D
  change cut (cell (true,true,true,true)) + cut (cell (false,false,false,false)) + cut (cell (true,true,false,false)) + cut (cell (false,false,true,true)) + cut (cell (true,false,true,false)) + cut (cell (false,true,false,true)) ≤ _ at pk
  omega


lemma signs (deg : Fin n → ℕ) (cut : Finset (Fin n) → ℕ)
    (O : Finset (Fin n)) (ho : O = univ.filter (fun v => Odd (deg v)))
    (hk : 2 ≤ k) (six : O.card = 6) (conn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4*k ≤ cut S)
    (par : ∀ S, Even (cut S) ↔ Even (O ∩ S).card)
    (sym : ∀ S, cut Sᶜ = cut S)
    (A : Finset (Fin n)) (sub : A ⊆ O) (three : A.card = 3)
    (splitPair : ∀ S, cut S = 4*k → ∀ x y, x ≠ y → O ∩ S = {x,y} → (x ∈ A ↔ y ∉ A))
    (wide : ∀ S, O ∩ S = A → 6*k+3 ≤ cut S) :
    ∃ z : Fin n → ℤ, (∀ v, Even ((deg v : ℤ) + (↑(2 * k + 1 : ℕ) : ℤ) * z v)) ∧
      ∀ S : Finset (Fin n), |(↑(2 * k + 1 : ℕ) : ℤ) * ∑ v ∈ S, z v| ≤ (cut S : ℤ) := by
  let z := fun v => (2 : ℤ)*(if v ∈ A then 1 else 0) - (if v ∈ O then 1 else 0)
  have val (S : Finset (Fin n)) :
      ∑ v ∈ S, z v = (2 : ℤ)*(A ∩ S).card - (O ∩ S).card := by
    unfold z
    rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_boole]
    have eq (X : Finset (Fin n)) : S.filter (· ∈ X) = X ∩ S := by ext; simp [and_comm]
    rw [eq,eq]
  have zero (S : Finset (Fin n)) : (∑ v ∈ S, z v) + (∑ v ∈ Sᶜ, z v) = 0 := by
    rw [sum_add_sum_compl, val, inter_univ, inter_univ, three, six]; norm_num
  have two (S) (hs : cut S = 4*k) (h : (O ∩ S).card = 2) : ∑ v ∈ S, z v = 0 := by
    obtain ⟨x,y,ne,e⟩ := card_eq_two.mp h
    have d := splitPair S hs x y ne e
    have eq : A ∩ S = A ∩ {x,y} := by
      rw [← e, ← inter_assoc, inter_eq_left.mpr sub]
    rw [val,h,eq]
    by_cases hx : x ∈ A
    · have he : A ∩ {x,y} = {x} := by ext t; simp; grind
      rw [he]; norm_num
    · have he : A ∩ {x,y} = {y} := by ext t; simp; grind
      rw [he]; norm_num
  have upper (S : Finset (Fin n)) : (↑(2*k+1 : ℕ) : ℤ) * ∑ v ∈ S, z v ≤ (cut S : ℤ) := by
    have v := val S
    have ca : (A ∩ S).card ≤ 3 := (card_le_card inter_subset_left).trans three.le
    have co : (A ∩ S).card ≤ (O ∩ S).card := card_le_card (inter_subset_inter sub (Subset.refl _))
    let d := ∑ x ∈ S, z x
    have vd : d ≤ 3 := by unfold d; omega
    change _ * d ≤ _
    by_cases t : d ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) t).trans (by positivity)
    have sn : S.Nonempty := nonempty_iff_ne_empty.mpr (by intro h; simp [d,h] at t)
    have su : S ≠ univ := by intro h; simp [d,h,val,three,six] at t
    have low := conn S sn su
    by_cases top : d = 3
    · have e : O ∩ S = A := by
        have ca' : A ∩ S = A := eq_of_subset_of_card_le inter_subset_left (by unfold d at top; omega)
        exact eq_of_subset_of_card_le
          (show A ⊆ O ∩ S by rw [← ca']; exact inter_subset_inter sub (Subset.refl _))
          (by unfold d at top; omega) |>.symm
      have := wide S e
      rw [top]; push_cast; omega
    by_cases mid : d = 2
    · have even := par S
      rw [Nat.even_iff,Nat.even_iff] at even
      have hh : (O ∩ S).card = 2 ∨ (O ∩ S).card = 4 := by unfold d at mid; omega
      have big : 4*k+2 ≤ cut S := by
        by_contra! h
        have eq : cut S = 4*k := by omega
        rcases hh with hh | hh
        · have := two S eq hh; unfold d at mid; omega
        have hc : (O ∩ Sᶜ).card = 2 := by
          have e : O ∩ Sᶜ = O \ S := by ext; simp
          rw [e,card_sdiff]
          rw [inter_comm] at hh
          omega
        have := two Sᶜ ((sym S).trans eq) hc
        have := zero S
        unfold d at mid; omega
      rw [mid]; push_cast; omega
    rw [show d = 1 by omega, mul_one]
    push_cast
    omega
  refine ⟨z, ?_, ?_⟩
  · intro v
    have e : v ∈ O ↔ Odd (deg v) := by simp [ho]
    rw [Int.even_add', Int.odd_mul]
    have w : Odd (↑(2*k+1 : ℕ) : ℤ) := by exact_mod_cast (show Odd (2*k+1) from ⟨k,rfl⟩)
    rw [and_iff_right w]
    have h : Odd (↑(deg v) : ℤ) ↔ Odd (deg v) := by simp
    rw [h, ← e]
    unfold z
    split_ifs <;> norm_num [Int.odd_iff] <;> omega
  · intro S
    refine abs_le.mpr ⟨?_,upper S⟩
    have e := upper Sᶜ
    rw [sym S, show ∑ v ∈ Sᶜ, z v = -(∑ v ∈ S, z v) by have := zero S; omega, mul_neg] at e
    omega

set_option maxHeartbeats 3200000 in
theorem sixOdd (l r : Fin m → Fin n) (deg : Fin n → ℕ) (cut : Finset (Fin n) → ℕ)
    (hd : ∀ v, deg v = ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ))
    (hc : ∀ S, cut S = ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1)
    (hk : 2 ≤ k) (conn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4*k ≤ cut S)
    (six : (univ.filter fun v => Odd (deg v)).card = 6) :
    ∃ z : Fin n → ℤ, (∀ v, Even ((deg v : ℤ) + (↑(2 * k + 1 : ℕ) : ℤ) * z v)) ∧
      ∀ S : Finset (Fin n), |(↑(2 * k + 1 : ℕ) : ℤ) * ∑ v ∈ S, z v| ≤ (cut S : ℤ) := by
  let O := univ.filter fun v => Odd (deg v)
  change O.card = 6 at six
  have par (S) : Even (cut S) ↔ Even (O ∩ S).card := parityCut l r deg cut hd hc S
  have sym (S) : cut Sᶜ = cut S := by
    rw [hc,hc]; apply sum_congr rfl; intro e _; simp [not_iff_not]
  let R (x y : Fin n) := ∃ S, O ∩ S = {x,y} ∧ cut S = 4*k
  have unique : ∀ x y z, x ≠ y → x ≠ z → R x y → R x z → y = z := by
    rintro x y z xy xz ⟨S,hs,s⟩ ⟨T,ht,t⟩
    exact rigid O six cut conn par (submodularCut l r cut hc) xy xz hs ht s t
  have flip : ∀ x y, R x y → R y x := by
    rintro x y ⟨S,h,e⟩
    exact ⟨S,by rw [h,pair_comm],e⟩
  obtain ⟨a,b,U,hO,ab,au,bu,r₁⟩ := takeTwo R unique flip O (by omega)
  have four : U.card = 4 := by
    have := six
    rw [hO,card_insert_of_notMem (by simp [ab,au]),card_insert_of_notMem bu] at this
    omega
  obtain ⟨c,d,V,hU,cd,cv,dv,r₂⟩ := takeTwo R unique flip U (by omega)
  have two : V.card = 2 := by
    rw [hU,card_insert_of_notMem (by simp [cd,cv]),card_insert_of_notMem dv] at four
    omega
  obtain ⟨e,f,ef,hV⟩ := card_eq_two.mp two
  rw [hU,hV] at hO
  rw [hU,hV] at au bu
  rw [hV] at cv dv
  simp only [mem_insert,mem_singleton,not_or] at au bu cv dv
  obtain ⟨ac,ad,ae,af⟩ := au
  obtain ⟨bc,bd,be,bf⟩ := bu
  obtain ⟨ce,cf⟩ := cv
  obtain ⟨de,df⟩ := dv
  have pair (x y) (xy : x ≠ y) (hx : x ∈ O) (hy : y ∈ O) (h : R x y) :
      ({x,y} : Finset _) = {a,b} ∨ ({x,y} : Finset _) = {c,d} ∨ ({x,y} : Finset _) = {e,f} := by
    have u1 := r₁ x
    have u2 := r₁ y
    have v1 := r₂ x
    have v2 := r₂ y
    have h' := flip x y h
    rw [hO] at hx hy
    rw [hU,hV] at u1 u2
    rw [hV] at v1 v2
    simp only [mem_insert,mem_singleton] at hx hy u1 u2 v1 v2
    have alt : (x=a ∧ y=b) ∨ (x=b ∧ y=a) ∨ (x=c ∧ y=d) ∨ (x=d ∧ y=c) ∨
        (x=e ∧ y=f) ∨ (x=f ∧ y=e) := by grind
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | exact Or.inl rfl | exact Or.inl (pair_comm ..) |
        exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl (pair_comm ..)) |
        exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr (pair_comm ..))
  by_contra no
  have cheap (A : Finset (Fin n)) (sub : A ⊆ O) (three : A.card = 3)
      (u : a ∈ A ↔ b ∉ A) (v : c ∈ A ↔ d ∉ A) (w : e ∈ A ↔ f ∉ A) :
      ∃ S, O ∩ S = A ∧ cut S ≤ 6*k+1 := by
    by_contra! h
    apply no
    apply signs deg cut O rfl hk six conn par sym A sub three
    · intro S hs x y xy ht
      have hx : x ∈ O := (mem_inter.mp (show x ∈ O ∩ S by simp [ht])).1
      have hy : y ∈ O := (mem_inter.mp (show y ∈ O ∩ S by simp [ht])).1
      have cases := pair x y xy hx hy ⟨S,ht,hs⟩
      rcases cases with h | h | h <;>
        have xx := h ▸ (show x ∈ ({x,y} : Finset _) by simp) <;>
        have yy := h ▸ (show y ∈ ({x,y} : Finset _) by simp) <;>
        simp only [mem_insert,mem_singleton] at xx yy <;> grind
    · intro S he
      have e1 := h S he
      have e2 := par S
      rw [he,three,Nat.even_iff,Nat.even_iff] at e2
      omega
  obtain ⟨A,hA,qA⟩ := cheap {a,c,e}
    (by rw [hO]; intro x hx; simp at hx ⊢; tauto)
    (by simp [ac,ae,ce])
    (by simp [ab.symm,bc,be]) (by simp; grind) (by simp; grind)
  obtain ⟨B,hB,qB⟩ := cheap {a,c,f}
    (by rw [hO]; intro x hx; simp at hx ⊢; tauto)
    (by simp [ac,af,cf])
    (by simp [ab.symm,bc,bf]) (by simp; grind) (by simp; grind)
  obtain ⟨C,hC,qC⟩ := cheap {a,d,e}
    (by rw [hO]; intro x hx; simp at hx ⊢; tauto)
    (by simp [ad,ae,de])
    (by simp [ab.symm,bd,be]) (by simp; grind) (by simp; grind)
  obtain ⟨D,hD,qD⟩ := cheap {a,d,f}
    (by rw [hO]; intro x hx; simp at hx ⊢; tauto)
    (by simp [ad,af,df])
    (by simp [ab.symm,bd,bf]) (by simp; grind) (by simp; grind)
  have := crowded l r cut hc conn O six par a b c d e f hO ab ac ad ae af bc bd be bf cd ce cf de df ef
    A B C D hA hB hC hD
  omega


-- Reversing one edge changes the imbalance by two. With 2k edges available
-- we can therefore realize every class modulo the odd modulus 2k+1.
lemma adjust {k t : ℕ} (ht : 2*k ≤ t) (b : ℤ) :
    ∃ a : ℕ, a ≤ t ∧ (↑(2*k+1 : ℕ) : ℤ) ∣ b + ↑t - 2*↑a := by
  let q := (↑(2*k+1 : ℕ) : ℤ)
  let w := ((k : ℤ) + 1) * (b+t)
  have pos : 0 < q := by unfold q; omega
  have hp := Int.emod_nonneg w pos.ne'
  have hl := Int.emod_lt_of_pos w pos
  refine ⟨(w % q).toNat, by unfold q at hl hp ⊢; omega, 2 * (w / q) - (b+t), ?_⟩
  rw [Int.toNat_of_nonneg hp, Int.emod_def]
  change b + t - 2 * (w - q * (w / q)) = q * _
  unfold w q
  push_cast
  ring

lemma fromFlow (l r : Fin m → Fin n) (q : ℤ) (y : Fin m → ℤ)
    (hs : ∀ e, y e = 1 ∨ y e = -1)
    (hy : ∀ v, q ∣ (∑ e, ((if l e = v then y e else 0) - (if r e = v then y e else 0)))) :
    let deg (v : Fin n) : ℕ := ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ)
    let cut (S : Finset (Fin n)) : ℕ := ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1
    ∃ z : Fin n → ℤ, (∀ v, Even ((deg v : ℤ) + q * z v)) ∧
      ∀ S : Finset (Fin n), |q * ∑ v ∈ S, z v| ≤ (cut S : ℤ) := by
  intro deg cut
  choose z hz using hy
  refine ⟨z, ?_, ?_⟩
  · intro v
    unfold deg
    rw [← hz, Nat.cast_sum, ← sum_add_distrib]
    apply Finset.even_sum
    intro e _
    rcases hs e with he | he <;> by_cases a : l e = v <;> by_cases b : r e = v <;>
      norm_num [he,a,b,Int.even_iff]
  · intro S
    unfold cut
    rw [mul_sum]
    simp_rw [← hz]
    rw [sum_comm,Nat.cast_sum]
    apply le_trans (abs_sum_le_sum_abs ..)
    apply sum_le_sum
    intro e _
    rw [sum_sub_distrib, sum_ite_eq S (l e) (fun _ => y e), sum_ite_eq S (r e) (fun _ => y e)]
    rcases hs e with he | he <;> by_cases a : l e ∈ S <;> by_cases b : r e ∈ S <;>
      norm_num [he,a,b]

-- Contract x and y, orient the smaller graph, then reset only the edges
-- between them. The sum of their imbalances is unchanged.
set_option maxHeartbeats 1600000 in
lemma expandFlow {d : ℕ} (l r : Fin m → Fin n) (x y : Fin n) (xy : x ≠ y)
    (many : 2*k ≤ (univ.filter fun e => (l e = x ∧ r e = y) ∨ (l e = y ∧ r e = x)).card)
    (p : Fin n → Fin d) (eq : p x = p y)
    (sep : ∀ a b, p a = p b → a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (u : Fin m → ℤ) (hu : ∀ e, u e = 1 ∨ u e = -1)
    (flow : ∀ v, (↑(2*k+1 : ℕ) : ℤ) ∣
      ∑ e, ((if p (l e) = v then u e else 0) - (if p (r e) = v then u e else 0))) :
    ∃ w : Fin m → ℤ, (∀ e, w e = 1 ∨ w e = -1) ∧ ∀ v, (↑(2*k+1 : ℕ) : ℤ) ∣
      ∑ e, ((if l e = v then w e else 0) - (if r e = v then w e else 0)) := by
  let B := univ.filter fun e => (l e = x ∧ r e = y) ∨ (l e = y ∧ r e = x)
  let ext (e : Fin m) : ℤ :=
    if e ∈ B then 0 else (if l e = x then u e else 0) - (if r e = x then u e else 0)
  obtain ⟨a,ha,hdiv⟩ := adjust many (∑ e, ext e)
  obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq (show a ≤ B.card from ha)
  let w (e : Fin m) : ℤ := if e ∈ B then
      (if l e = x then 1 else -1) * (if e ∈ A then -1 else 1)
    else u e
  have good : ∀ e, w e = 1 ∨ w e = -1 := by
    intro e
    unfold w
    split_ifs <;> first | exact hu e | norm_num
  have iffB (e) : e ∈ B ↔ (l e = x ∧ r e = y) ∨ (l e = y ∧ r e = x) := by simp [B]
  let f (v : Fin n) (e : Fin m) := (if l e = v then w e else 0) - (if r e = v then w e else 0)
  have fx : (↑(2*k+1 : ℕ) : ℤ) ∣ ∑ e, f x e := by
    have form : ∀ e, f x e = ext e + (if e ∈ B then 1 else 0) - 2 * (if e ∈ A then 1 else 0) := by
      intro e
      by_cases h : e ∈ B
      · rcases (iffB e).mp h with ⟨i,j⟩ | ⟨i,j⟩ <;> by_cases t : e ∈ A <;>
          norm_num [f,w,ext,h,i,j,xy.symm,t]
      · simp [f,w,ext,h,show e ∉ A from fun t => h (hA t)]
    simp_rw [form]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
    change (↑(2*k+1 : ℕ) : ℤ) ∣ (∑ e, ext e) + ↑B.card - 2*↑a at hdiv
    simpa [← sum_filter,hcard] using hdiv
  refine ⟨w,good,?_⟩
  intro v
  by_cases vx : v = x
  · subst v; exact fx
  by_cases vy : v = y
  · subst v
    have fibre (z) : p z = p x ↔ z = x ∨ z = y := by
      constructor
      · intro h; have := sep z x h; tauto
      · rintro (rfl|rfl) <;> simp [eq]
    have both : (↑(2*k+1 : ℕ) : ℤ) ∣ (∑ e, f x e) + ∑ e, f y e := by
      rw [← sum_add_distrib]
      convert flow (p x) using 1
      apply sum_congr rfl
      intro e _
      by_cases h : e ∈ B
      · rcases (iffB e).mp h with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [f,i,j,eq,xy,xy.symm]
      · simp only [f,w,h,if_false,fibre]
        split_ifs <;> grind
    exact (dvd_add_right fx).mp both
  have fibre (z) : p z = p v ↔ z = v := by
    constructor
    · intro h; have := sep z v h; grind
    · exact fun h => congrArg p h
  convert flow (p v) using 1
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ B
  · rcases (iffB e).mp h with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [fibre,i,j,Ne.symm vx,Ne.symm vy]
  · simp [fibre,w,h]

-- The induction uses @kumagi's fewOdd, fourOdd, and orient from the parent.
set_option maxHeartbeats 2400000 in

theorem main : H1 → H2 → OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2.H2 := by
  intro geom thin k n m hk
  suffices all : ∀ (n : ℕ) (D : SimpleGraph (Fin n)) (l r : Fin m → Fin n),
      IsPlanar D → (∀ e, l e = r e ∨ D.Adj (l e) (r e)) →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4*k ≤ ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1) →
      ∃ w : Fin m → ℤ, (∀ e, w e = 1 ∨ w e = -1) ∧ ∀ v, (↑(2*k+1 : ℕ) : ℤ) ∣
        ∑ e, ((if l e = v then w e else 0) - (if r e = v then w e else 0)) by
    intro D l r pl supp conn _ _ _
    obtain ⟨w,hs,hb⟩ := all n D l r pl supp conn
    exact fromFlow l r _ w hs hb
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro D l r pl supp conn
    let deg (v : Fin N) : ℕ := ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ)
    let cut (S : Finset (Fin N)) : ℕ := ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1
    by_cases large : 8 ≤ (univ.filter fun v => Odd (deg v)).card
    · by_cases small : ∀ x y : Fin N, x ≠ y →
          (univ.filter fun e => (l e = x ∧ r e = y) ∨ (l e = y ∧ r e = x)).card < 2*k
      · exact thin k N m hk D l r pl supp conn small large
      push Not at small
      obtain ⟨x,y,xy,many⟩ := small
      have adj : D.Adj x y := by
        obtain ⟨e,he⟩ := card_pos.mp (lt_of_lt_of_le (by omega) many)
        have h := supp e
        rcases (mem_filter.mp he).2 with ⟨a,b⟩ | ⟨a,b⟩
        · rw [a,b] at h; exact h.resolve_left xy
        · rw [a,b] at h; exact (h.resolve_left xy.symm).symm
      obtain ⟨d,E,p,lt,plane,onto,eq,sep,edge⟩ := geom N D x y pl adj
      have support (e) : p (l e) = p (r e) ∨ E.Adj (p (l e)) (p (r e)) := by
        rcases supp e with he | he
        · exact Or.inl (congrArg p he)
        · exact edge _ _ he
      have connected (S : Finset (Fin d)) (h : S.Nonempty) (ne : S ≠ univ) :
          4*k ≤ ∑ e, if (p (l e) ∈ S ↔ p (r e) ∈ S) then (0 : ℕ) else 1 := by
        let T := univ.filter fun v => p v ∈ S
        have non : T.Nonempty := by
          obtain ⟨a,ha⟩ := h
          obtain ⟨v,rfl⟩ := onto a
          exact ⟨v, by simp [T,ha]⟩
        have prop : T ≠ univ := by
          intro hT
          apply ne
          apply eq_univ_of_forall
          intro a
          obtain ⟨v,rfl⟩ := onto a
          have : v ∈ T := by rw [hT]; simp
          exact (mem_filter.mp this).2
        simpa [T] using conn T non prop
      obtain ⟨u,hu,flow⟩ := ih d lt E (p ∘ l) (p ∘ r) plane support connected
      exact expandFlow l r x y xy many p eq sep u hu flow
    have charge : ∃ z : Fin N → ℤ, (∀ v, Even ((deg v : ℤ) + (↑(2*k+1 : ℕ) : ℤ) * z v)) ∧
        ∀ S : Finset (Fin N), |(↑(2*k+1 : ℕ) : ℤ) * ∑ v ∈ S, z v| ≤ (cut S : ℤ) := by
      by_cases h : 4 ≤ (univ.filter fun v => Odd (deg v)).card
      · have he : Even (univ.filter fun v => Odd (deg v)).card := by
          rw [← even_sum_iff_even_card_odd, handshaking l r deg cut (fun _ => rfl) (fun _ => rfl)]
          simp [cut]
        rw [Nat.even_iff] at he
        by_cases h4 : (univ.filter fun v => Odd (deg v)).card = 4
        · exact fourOdd l r deg cut (fun _ => rfl) (fun _ => rfl) hk conn h4
        · exact sixOdd l r deg cut (fun _ => rfl) (fun _ => rfl) hk conn (by omega)
      · exact fewOdd l r deg cut (fun _ => rfl) (fun _ => rfl) hk conn h
    obtain ⟨z,hp,hb⟩ := charge
    obtain ⟨u,hu,bal⟩ := orient l r deg cut (fun _ => rfl) (fun _ => rfl) _ z hp hb
    exact ⟨u,hu,fun v => ⟨z v,bal v⟩⟩

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2_H2_R1

