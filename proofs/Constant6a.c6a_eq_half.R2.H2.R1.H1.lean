import OMAReductions.R_Constant6a_c6a_eq_half_R2_H2_R1

-- Credit: @grosslynne397-ai
-- Source: the template placement step by @Qwert-ly, PR #408231.
-- A site is an n by J array of triples. Each edge translates a template
-- in one row, with b possible slopes. A shear changes the slope without
-- changing the template labels. Different petals at any site are disjoint.

open Finset Fintype Filter
open scoped Classical Topology
namespace TemplateCopies

-- Count functions missing a prescribed pattern on disjoint copies of T.
-- Split the domain into the copies and their complement.
private lemma misses {D T X B : Type} [Fintype D] [Fintype T] [Fintype X] [Fintype B]
    [DecidableEq X] [DecidableEq T] [DecidableEq B] [Nonempty B] (p : D × T → X) (hp : Function.Injective p) (a : T → B)
    (r : ℝ) (_hr : 0 ≤ r)
    (bound : (Fintype.card (T → B) : ℝ) - 1 ≤ r * Fintype.card (T → B)) :
    ((univ.filter fun w : X → B => ∀ d, (fun t => w (p (d,t))) ≠ a).card : ℝ) ≤
      r ^ Fintype.card D * Fintype.card (X → B) := by
  classical
  let U := {x : X // x ∉ Set.range p}
  let Bad := univ.filter fun w : X → B => ∀ d, (fun t => w (p (d,t))) ≠ a
  let code : ↥Bad → (D → {v : T → B // v ≠ a}) × (U → B) :=
    fun w => (fun d => ⟨fun t => w.val (p (d,t)), (mem_filter.mp w.property).2 d⟩,
      fun x => w.val x.val)
  have hi : Function.Injective code := by
    intro w v eq
    apply Subtype.ext
    funext x
    by_cases h : x ∈ Set.range p
    · obtain ⟨⟨d,t⟩,rfl⟩ := h
      exact congrFun (congrArg Subtype.val (congrFun (congrArg Prod.fst eq) d)) t
    · exact congrFun (congrArg Prod.snd eq) ⟨x,h⟩
  have raw := Fintype.card_le_of_injective code hi
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun] at raw
  have ce : Fintype.card {v : T → B // v ≠ a} = Fintype.card (T → B) - 1 := by
    rw [Fintype.card_subtype_compl (fun v : T → B => v = a), Fintype.card_subtype_eq]
  rw [ce] at raw
  let e : (D × T) ⊕ U ≃ X :=
    (Equiv.sumCongr (Equiv.ofInjective p hp) (Equiv.refl U)).trans (Equiv.sumCompl _)
  have size : Fintype.card (X → B) =
      Fintype.card (T → B) ^ Fintype.card D * Fintype.card (U → B) := by
    simp only [Fintype.card_fun, ← Fintype.card_congr e, Fintype.card_sum,
      Fintype.card_prod, pow_add, ← pow_mul]
    rw [Nat.mul_comm (Fintype.card D)]
  have pos : 1 ≤ Fintype.card (T → B) := Fintype.card_pos
  have raw' := Nat.cast_le (α := ℝ) |>.mpr raw
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub pos,Nat.cast_one] at raw'
  refine raw'.trans ?_
  rw [size,Nat.cast_mul,Nat.cast_pow,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast pos)) bound _)
    (by positivity)

-- The row alphabet has size 3 b². Choose b once, then increase the number
-- of rows: the failure probability decays faster than the site count grows.
private lemma scales (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (s k : ℕ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ 1 ≤ n ∧
      (k:ℝ) * ((((3:ℝ) * b^2)^s)^n * s) * r^(n*b) ≤ 1 := by
  have tend := (tendsto_pow_const_mul_const_pow_of_lt_one (2*s) hr hr').const_mul
    ((3:ℝ)^s)
  rw [mul_zero] at tend
  obtain ⟨b,hb,h⟩ := ((eventually_ge_atTop 2).and
    (tend.eventually (gt_mem_nhds zero_lt_one))).exists
  let u := ((3:ℝ) * b^2)^s * r^b
  have hu : u < 1 := by
    dsimp [u]; rw [mul_pow,← pow_mul,mul_assoc]; exact h
  refine ⟨b,hb,?_⟩
  intro m
  have tend' := (tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [u]; positivity) hu).const_mul
    ((k:ℝ)*s)
  rw [mul_zero] at tend'
  obtain ⟨n,hn,low⟩ := ((eventually_ge_atTop (max m 1)).and
    (tend'.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨n,(le_max_left _ _).trans hn,(le_max_right _ _).trans hn,?_⟩
  dsimp [u] at low
  rw [mul_pow _ (r^b), ← pow_mul r b n, Nat.mul_comm b n] at low
  calc
    _ = (k:ℝ)*s * ((((3:ℝ) * b^2)^s)^n * r^(n*b)) := by ring
    _ ≤ 1 := low.le

variable {J B : Type} {b n : ℕ}

private abbrev V (b : ℕ) := ZMod 3 × ZMod b × ZMod b
private abbrev Site (J : Type) (b n : ℕ) := Fin n × J → V b
private abbrev Dir (b n : ℕ) := Fin n × ZMod b
private abbrev Edge (J : Type) (b n : ℕ) := Site J b n × Dir b n

private noncomputable def offset (d : Dir b n) (j : J) : Site J b n :=
  fun k => if k = (d.1,j) then (1,1,d.2) else 0

private noncomputable def place (e : Edge J b n) (j : J) : Site J b n :=
  e.1 + offset e.2 j

private lemma label_inj (e : Edge J b n) : Function.Injective (place e) := by
  intro j k h
  have he : offset e.2 j = offset e.2 k := add_left_cancel h
  by_contra ne
  have := congrArg Prod.fst (congrFun he (e.2.1,j))
  simp [offset,ne] at this

-- The marker at the positive endpoint of a directed difference is 1 in
-- ZMod 3, which is distinct from 0 and -1.
private lemma recover {d e : Dir b n} {j k l m : J} (jk : j ≠ k)
    (h : offset d j - offset d k = offset e l - offset e m) :
    d = e ∧ j = l ∧ k = m := by
  have key : (d.1,j) = (e.1,l) := by
    by_contra ne
    have f := congrArg Prod.fst (congrFun h (d.1,j))
    by_cases a : (d.1,j) = (e.1,m)
    · have neg : (d.1,j) ≠ (d.1,k) := by simp [jk]
      simp only [Pi.sub_apply,offset, if_neg neg, if_neg ne, if_pos a] at f
      have bad : (1 : ZMod 3) = -1 := by simpa using f
      exact absurd bad (by decide)
    · have neg : (d.1,j) ≠ (d.1,k) := by simp [jk]
      simp only [Pi.sub_apply,offset, if_neg neg, if_neg ne, if_neg a] at f
      simp at f
  obtain ⟨eq,jl⟩ := Prod.mk.inj key
  subst l
  have jm : j ≠ m := by
    rintro rfl
    rw [sub_self,sub_eq_zero] at h
    exact jk (label_inj (0,d) (congrArg ((0 : Site J b n) + ·) h))
  have slope := congrArg (fun v : V b => v.2.2) (congrFun h (d.1,j))
  have de : d = e := Prod.ext eq (by simpa [offset,eq,jk,jm] using slope)
  subst e
  have km := sub_right_inj.mp h
  exact ⟨rfl,rfl,label_inj (0,d) (congrArg ((0 : Site J b n) + ·) km)⟩

private lemma linearity (x y : Edge J b n) (ne : x ≠ y) :
    ∃ z, ∀ j k, place x j = place y k → place x j = z := by
  by_cases h : ∃ j k, place x j = place y k
  · obtain ⟨j,k,h⟩ := h
    refine ⟨place x j, fun l m hl => ?_⟩
    by_cases lj : l = j
    · rw [lj]
    have diff : offset x.2 l - offset x.2 j = offset y.2 m - offset y.2 k := by
      calc
        _ = place x l - place x j := by unfold place; abel
        _ = place y m - place y k := by rw [hl,h]
        _ = _ := by unfold place; abel
    obtain ⟨e,rfl,_⟩ := recover lj diff
    unfold place at hl
    rw [e] at hl
    exact (ne (Prod.ext (add_right_cancel hl) e)).elim
  · exact ⟨0, fun j k he => (h ⟨j,k,he⟩).elim⟩

private def shear (u : ZMod b) (v : V b) : V b :=
  (v.1,v.2.1,v.2.2 + v.2.1 * u)

private lemma shear_add (u : ZMod b) (v w : V b) :
    shear u (v+w) = shear u v + shear u w := by
  simp [shear,add_mul]
  ring

private def move (s : Equiv.Perm (Fin n)) (u : ZMod b) (x : Site J b n) : Site J b n :=
  fun z => shear u (x (s.symm z.1,z.2))

private lemma unmove (s : Equiv.Perm (Fin n)) (u : ZMod b) (x : Site J b n) :
    move s.symm (-u) (move s u x) = x := by
  funext z
  simp [move,shear]

private lemma symmetry (x y : Edge J b n) :
    ∃ (σ : Equiv.Perm (Site J b n)) (τ : Equiv.Perm (Edge J b n)),
      τ x = y ∧ ∀ r j, σ (place r j) = place (τ r) j := by
  classical
  let s := Equiv.swap x.2.1 y.2.1
  let t := y.2.2 - x.2.2
  let v := y.1 - move s t x.1
  let σ : Equiv.Perm (Site J b n) :=
    { toFun := fun a => move s t a + v
      invFun := fun a => move s.symm (-t) (a-v)
      left_inv := by intro a; dsimp only; rw [add_sub_cancel_right,unmove]
      right_inv := by
        intro a
        have h := unmove s.symm (-t) (a-v)
        simp only [Equiv.symm_symm,neg_neg] at h
        dsimp only
        rw [h, sub_add_cancel] }
  let π := s.prodCongr (Equiv.addRight t)
  refine ⟨σ, σ.prodCongr π, ?_, ?_⟩
  · apply Prod.ext
    · change move s t x.1 + (y.1 - move s t x.1) = y.1
      abel
    · apply Prod.ext
      · exact Equiv.swap_apply_left _ _
      · change x.2.2 + (y.2.2 - x.2.2) = _
        abel
  · intro r j
    change move s t (r.1 + offset r.2 j) + v =
      (move s t r.1 + v) + offset (π r.2) j
    have add (a c : Site J b n) : move s t (a+c) = move s t a + move s t c :=
      funext fun _ => shear_add _ _ _
    have off : move s t (offset r.2 j) = offset (π r.2) j := by
      funext z
      change shear t (offset r.2 j (s.symm z.1,z.2)) =
        offset (s r.2.1,r.2.2+t) j z
      obtain ⟨z1,z2⟩ := z
      simp only [offset,Prod.mk.injEq,Equiv.symm_apply_eq]
      split <;> simp [shear]
    rw [add,off]
    abel

set_option maxHeartbeats 350000 in
private lemma good_fraction [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B] [NeZero b] [Nonempty B] (a : J → B) (ha : Function.Surjective a)
    (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (rate : ∀ j : J, (Fintype.card ({l : J // l ≠ j} → B) : ℝ) - 1 ≤
      r * Fintype.card ({l : J // l ≠ j} → B))
    (small : (k:ℝ) * ((Fintype.card (Site J b n):ℝ) * Fintype.card J)
      * r ^ Fintype.card (Dir b n) ≤ 1) :
    ∃ W : Finset (Site J b n → B),
      (k-1) * Fintype.card (Site J b n → B) ≤ k * W.card ∧
      ∀ w ∈ W, ∀ x, ∃ i : Edge J b n, (∃ j, place i j = x) ∧ ∀ j, w (place i j) = a j := by
  classical
  let X := Site J b n
  let D := Dir b n
  let petal (x : X) (j : J) (z : D × {l : J // l ≠ j}) :=
    x - offset z.1 j + offset z.1 z.2.val
  have inj (x : X) (j : J) : Function.Injective (petal x j) := by
    rintro ⟨d,l⟩ ⟨e,m⟩ h
    have eq : offset d l.val - offset d j = offset e m.val - offset e j := by
      calc
        _ = petal x j (d,l) - x := by simp only [petal]; abel
        _ = petal x j (e,m) - x := by rw [h]
        _ = _ := by unfold petal; dsimp; abel
    obtain ⟨h1,h2,_⟩ := recover l.property eq
    exact Prod.ext h1 (Subtype.ext h2)
  let bad (z : X × J) := univ.filter fun w : X → B => ∀ d : D,
    (fun l : {l : J // l ≠ z.2} => w (petal z.1 z.2 (d,l))) ≠ (fun l => a l.val)
  let F := univ.biUnion bad
  have each (z : X × J) : ((bad z).card : ℝ) ≤
      r ^ Fintype.card D * Fintype.card (X → B) :=
    misses (petal z.1 z.2) (inj _ _) (fun l => a l.val) r hr (rate z.2)
  have ub : (F.card:ℝ) ≤ ((Fintype.card X:ℝ)*Fintype.card J) *
      (r ^ Fintype.card D * Fintype.card (X → B)) := by
    have u : F.card ≤ ∑ z : X × J, (bad z).card := card_biUnion_le
    apply le_trans (Nat.cast_le (α := ℝ) |>.mpr u)
    rw [Nat.cast_sum]
    refine (sum_le_sum (fun z _ => each z)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  have cap : k * F.card ≤ Fintype.card (X → B) := by
    have h : (k:ℝ) * F.card ≤ Fintype.card (X → B) := by
      apply (mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg k)).trans
      calc
        _ = ((k:ℝ) * ((Fintype.card X:ℝ)*Fintype.card J) * r ^ Fintype.card D) *
            Fintype.card (X → B) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) small
    exact_mod_cast h
  refine ⟨Fᶜ,?_,?_⟩
  · rw [card_compl, Nat.sub_mul,one_mul,Nat.mul_sub]
    exact Nat.sub_le_sub_left cap _
  · intro w hw x
    obtain ⟨j,hj⟩ := ha (w x)
    have good : w ∉ bad (x,j) := fun h => (mem_compl.mp hw)
      (mem_biUnion.mpr ⟨(x,j),mem_univ _,h⟩)
    have ok : ∃ d : D, (fun l : {l : J // l ≠ j} => w (petal x j (d,l))) = (fun l => a l.val) := by
      by_contra! no
      exact good (mem_filter.mpr ⟨mem_univ _, no⟩)
    obtain ⟨d,hd⟩ := ok
    refine ⟨(x - offset d j,d),⟨j,by change x - offset d j + offset d j = x; exact sub_add_cancel _ _⟩,?_⟩
    intro l
    by_cases h : l = j
    · subst l
      simpa only [place,sub_add_cancel] using hj.symm
    · exact congrFun hd ⟨l,h⟩


end TemplateCopies

open TemplateCopies

set_option maxHeartbeats 350000 in
theorem OMA.solution : OMA.R_Constant6a_c6a_eq_half_R2_H2_R1.H1 := by
  classical
  intro J B _ _ hB a ha k _hk
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hs : 1 ≤ Fintype.card J := by
    have h := Fintype.card_le_of_surjective a ha
    omega
  let Q := (Fintype.card B:ℝ) ^ Fintype.card J
  have hq : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast (show 1 ≤ Fintype.card B by omega))
  have pos : 0 < Q := by linarith
  let r := (Q-1)/Q
  have hr : 0 ≤ r := div_nonneg (by linarith) pos.le
  have lt : r < 1 := (div_lt_one pos).mpr (by linarith)
  have rate (j : J) : (Fintype.card ({l : J // l ≠ j} → B) : ℝ) - 1 ≤
      r * Fintype.card ({l : J // l ≠ j} → B) := by
    let M := (Fintype.card ({l : J // l ≠ j} → B) : ℝ)
    have le : M ≤ Q := by
      unfold M Q
      rw [Fintype.card_fun,Nat.cast_pow]
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Fintype.card B by omega))
        (Fintype.card_subtype_le _)
    change M-1 ≤ (Q-1)/Q*M
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith only [le]
  obtain ⟨b,hb,large⟩ := scales r hr lt (Fintype.card J) k
  have : NeZero b := ⟨by omega⟩
  refine ⟨b,by omega,?_⟩
  intro m
  obtain ⟨n,hm,hn,small⟩ := large m
  let X := Site J b n
  let I := Edge J b n
  have dx : Fintype.card X = ((3*b^2)^Fintype.card J)^n := by
    simp only [X,Site,V,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    rw [← pow_mul, Nat.mul_comm n, sq]
  have dd : Fintype.card (Dir b n) = n*b := by simp [Dir,ZMod.card]
  have hnX : 2^n ≤ Fintype.card X := by
    rw [dx]
    apply Nat.pow_le_pow_left
    have lo : 1 ≤ b^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact le_trans (by omega : 2 ≤ 3*b^2)
      (Nat.le_self_pow (by omega) _)
  refine ⟨X,I,inferInstance,inferInstance,inferInstance,place,?_,?_,
    label_inj,?_,linearity,symmetry,?_⟩
  · exact hm.trans ((Nat.lt_two_pow_self (n := n)).le.trans hnX)
  · have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hnX
    change Fintype.card (X × Dir b n) ≤ _
    rw [Fintype.card_prod,dd]
    calc
      _ = b * Fintype.card X * n := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  · intro x j
    have many : 1 < Fintype.card (Dir b n) := by
      rw [dd]
      exact lt_of_lt_of_le (by omega : 1 < b) (Nat.le_mul_of_pos_left _ hn)
    have : Nontrivial (Dir b n) := Fintype.one_lt_card_iff_nontrivial.mp many
    obtain ⟨u,v,ne⟩ := exists_pair_ne (Dir b n)
    exact ⟨(x-offset u j,u),(x-offset v j,v),fun e => ne (congrArg Prod.snd e),
      sub_add_cancel _ _,sub_add_cancel _ _⟩
  · apply good_fraction a ha k r hr rate
    change (k:ℝ) * ((Fintype.card X:ℝ) * Fintype.card J) * r ^ Fintype.card (Dir b n) ≤ 1
    rw [dx,dd]
    push_cast
    exact small
