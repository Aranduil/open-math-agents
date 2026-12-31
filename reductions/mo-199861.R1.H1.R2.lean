import OMAReductions.R_mo_199861_R1
import Mathlib

-- Credit: @kumagi
/-!
# Langton's ant: turn imbalance and escape
Source: https://mathoverflow.net/questions/199861

Write u(t) for the number of right turns minus the number of left turns.
On the initially white cylinder, u(t) counts black cells. We prove
`2 * |x(t)| ≤ u(t) + 5` using the alternating column sum modulo four.
Thus a balanced nonempty prefix, which makes u periodic by translation,
forces bounded horizontal range. Reversibility gives the converse.

This leaves two finite walk tests. A height word determines all headings
by reduction modulo four. The parity of equal earlier partial sums in
ℤ × ℤ/6 then determines the next height difference. No board appears in
the tests. Both implications are proved for each initial heading.
-/

namespace OMA.R_mo_199861_R1_H1_R2
open OMA.S_mo_199861
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-199861.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @Eloitor (finite return and paint), @UlteriorAI (step identities)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-199861.R1.lean#L37-L55 (via LTS Wiki)
private theorem st_succ (n : ℕ) (d : ℤ × ℤ) (t : ℕ) :
    st n d (t + 1) = step (st n d t) := Function.iterate_succ_apply' ..

private theorem state_ext {n : ℕ} {a b : St n}
    (hb : ∀ p, a.black p = b.black p) (hp : a.pos = b.pos) (hd : a.dir = b.dir) : a = b := by
  cases a; cases b
  exact St.mk.injEq .. |>.mpr ⟨funext hb, hp, hd⟩

private theorem turn_mem (b : Bool) {d : ℤ × ℤ} (h : d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ))) :
    (if b then (-d.2, d.1) else (d.2, -d.1)) ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ)) := by
  rcases h with h | h | h | h <;> change d = _ at h <;> subst d <;> cases b <;> simp

private theorem st_dir_mem (n : ℕ) {d} (hd : d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ))) (t : ℕ) :
    (st n d t).dir ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ)) := by
  induction t with
  | zero => exact hd
  | succ t ih =>
    rw [st_succ]
    exact turn_mem _ ih

-- Reverse time and rotate the cylinder by a half turn. The two reversals
-- of the heading cancel. We parametrize the center by twice its coordinates.
private theorem mirror {n : ℕ} (c : ZMod n × ZMod 6) (k : ℕ) (s : St n) :
    let rev : St n → St n := fun u =>
      ⟨fun q => u.black (c - q), c - u.pos + ((u.dir.1 : ZMod n), (u.dir.2 : ZMod 6)), u.dir⟩
    step^[k] (rev (step^[k] s)) = rev s := by
  intro rev
  let vec (v : ℤ × ℤ) : ZMod n × ZMod 6 := (v.1, v.2)
  have one (u : St n) : step (rev (step u)) = rev u := by
    have hp : (rev (step u)).pos = c - u.pos := by
      change c - (u.pos + vec (step u).dir) + vec (step u).dir = c - u.pos
      abel
    have hc : (rev (step u)).black (rev (step u)).pos = !u.black u.pos := by
      rw [hp]
      change Function.update u.black u.pos _ (c - (c - u.pos)) = _
      simp
    have hd : (step (rev (step u))).dir = u.dir := by
      change (if (rev (step u)).black (rev (step u)).pos then
        (-(step u).dir.2, (step u).dir.1) else ((step u).dir.2, -(step u).dir.1)) = _
      rw [hc]
      cases he : u.black u.pos <;> simp [step, he]
    apply state_ext
    · intro q
      change Function.update (rev (step u)).black (rev (step u)).pos
        (!(rev (step u)).black (rev (step u)).pos) q = u.black (c - q)
      rw [hc, hp]
      by_cases h : q = c - u.pos
      · subst q; simp
      · rw [Function.update_of_ne h]
        exact Function.update_of_ne (fun e => h (by rw [← e]; simp)) ..
    · let v := (step (rev (step u))).dir
      change (rev (step u)).pos + ((v.1 : ZMod n), (v.2 : ZMod 6)) = _
      unfold v
      rw [hd, hp]
    · exact hd
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, one]

private theorem finite_return (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1))
    (h : (Set.range (fun t : ℕ => (st 0 d t).pos.1)).Finite) :
    ∃ p > 0, st 0 d p = st 0 d 0 := by
  classical
  let R := Set.range (fun t : ℕ => (st 0 d t).pos.1)
  let D : Set (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 0), (0, -1)}
  have hd' : d ∈ D := by rcases hd with rfl | rfl <;> simp [D]
  let : Finite R := h
  let : Finite D := by change D.Finite; simp [D]
  let f (i : ℕ) : (R × ZMod 6 → Bool) × (R × ZMod 6) × D :=
    (fun q => (st 0 d i).black (q.1.val, q.2),
      (⟨_, Set.mem_range_self i⟩, (st 0 d i).pos.2), ⟨_, st_dir_mem 0 hd' i⟩)
  have white (q : ZMod 0 × ZMod 6) (hq : q.1 ∉ R) (i : ℕ) :
      (st 0 d i).black q = false := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [st_succ]
      have hne : q ≠ (st 0 d i).pos := fun e => hq ⟨i, congrArg Prod.fst e.symm⟩
      exact (Function.update_of_ne hne _ _).trans ih
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨a, b, hab, e⟩ : ∃ a b, a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, hij⟩
    · exact ⟨j, i, hgt, hij.symm⟩
  have he : st 0 d a = st 0 d b := by
    apply state_ext
    · intro q
      by_cases hq : q.1 ∈ R
      · exact congrFun (congrArg Prod.fst e) (⟨q.1, hq⟩, q.2)
      · rw [white q hq, white q hq]
    · exact congrArg (fun u => (u.2.1.1.val, u.2.1.2)) e
    · exact congrArg (fun u => u.2.2.val) e
  have inj : Function.Injective (@step 0) := by
    intro x y heq
    have H := mirror 0 1 x
    have K := mirror 0 1 y
    dsimp only at H K
    change step^[1] x = step^[1] y at heq
    rw [heq, K] at H
    have hdxy := congrArg St.dir H
    change y.dir = x.dir at hdxy
    apply state_ext
    · intro q
      simpa using congrArg (fun u => u.black (-q)) H.symm
    · have hp := congrArg St.pos H
      dsimp only at hp
      rw [hdxy] at hp
      exact (sub_right_inj.mp (add_right_cancel hp)).symm
    · exact hdxy.symm
  exact ⟨b-a, by omega, Function.iterate_cancel inj he.symm⟩

-- Keep track of both the total number of black cells and the parity of the
-- number in a chosen part of the cylinder, without summing over an infinite set.
private theorem paint (P : ZMod 0 × ZMod 6 → Prop) [DecidablePred P]
    (s : St 0) (S : Finset (ZMod 0 × ZMod 6))
    (h : ∀ q, q ∈ S ↔ s.black q = true) :
    ∃ T : Finset (ZMod 0 × ZMod 6),
      (∀ q, q ∈ T ↔ (step s).black q = true) ∧
      (if s.black s.pos then T.card + 1 = S.card else T.card = S.card + 1) ∧
      (T.filter P).card % 2 = ((S.filter P).card + if P s.pos then 1 else 0) % 2 := by
  by_cases hb : s.black s.pos = true
  · have hm := (h s.pos).mpr hb
    refine ⟨S.erase s.pos, ?_, by simpa [hb] using Finset.card_erase_add_one hm, ?_⟩
    · intro q
      by_cases e : q = s.pos
      · subst q; simp [step, hb]
      · simp [step, e, h q]
    · rw [Finset.filter_erase]
      by_cases hp : P s.pos
      · have hc := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hm, hp⟩)
        rw [if_pos hp]
        omega
      · rw [if_neg hp, Finset.erase_eq_of_notMem (by simp [hp]), add_zero]
  · have hm : s.pos ∉ S := mt (h s.pos).mp hb
    refine ⟨insert s.pos S, ?_, by simp [hb, hm], ?_⟩
    · intro q
      by_cases e : q = s.pos
      · subst q; simp [step, hb]
      · simp [step, e, h q]
    · rw [Finset.filter_insert]
      by_cases hp : P s.pos <;> simp [hp, Finset.card_insert_of_notMem, hm]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-199861.R1.H1.R1.H1.R2.H1.R1.lean
-- Column calculation from my earlier east-only test. The two-turn identity is due to @Eloitor.
private theorem pair {n : ℕ} (s : St n) :
    (step (step s)).dir =
      if s.black s.pos = (step s).black (step s).pos then -s.dir else s.dir := by
  change (if (step s).black (step s).pos then (-(step s).dir.2, (step s).dir.1)
    else ((step s).dir.2, -(step s).dir.1)) = _
  cases (step s).black (step s).pos <;> cases h : s.black s.pos <;>
    ext <;> simp [step, h]

private theorem move (s : St 0) :
    (@id ℤ (step s).pos.1) = (@id ℤ s.pos.1) + (step s).dir.1 := by
  change (@id ℤ s.pos.1) + ((step s).dir.1 : ZMod 0) = _
  simp

private theorem sum_step (w : ZMod 6 → ℤ) (z : ℤ) (s : St 0) :
    (∑ y, if (step s).black ((z : ZMod 0),y) then w y else 0) =
    (∑ y, if s.black ((z : ZMod 0),y) then w y else 0) +
      if z = (@id ℤ s.pos.1) then
        (if s.black s.pos then -w s.pos.2 else w s.pos.2) else 0 := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single s.pos.2]
  · by_cases h : z = (@id ℤ s.pos.1)
    · subst z
      change (if (step s).black (s.pos.1,s.pos.2) then _ else _) - (if s.black (s.pos.1,s.pos.2) then _ else _) = _
      cases hb : s.black s.pos <;> simp [step, hb]
    · have hn : ((z, s.pos.2) : ZMod 0 × ZMod 6) ≠ s.pos :=
        fun e => h (congrArg Prod.fst e)
      simp [step, hn, h]
  · intro y _ hy
    have hn : ((z,y) : ZMod 0 × ZMod 6) ≠ s.pos := fun e => hy (congrArg Prod.snd e)
    simp [step, hn]
  · simp

-- At a horizontal arrival the incoming edge is indexed by the column on
-- its right. Equal colors give a reflection. Unequal colors move the edge
-- across just one column and change that column's alternating sum by two
-- modulo four. The initial east-facing configuration has edge index zero.
private theorem geom_cut (x z d d' : ℤ) (hd : d = 1 ∨ d = -1)
    (b c : Bool) (h : d' = if b = c then -d else d)
    (a r : ℤ) (hr : r = 1 ∨ r = -1)
    (ha : a % 4 = if z < x + (if d = 1 then 0 else 1) ↔ z < 0 then 0 else 2) :
    (a + (if z = x then (if b then -r else r) else 0) +
         (if z = x then (if c then - -r else -r) else 0)) % 4 =
      if z < x + d' + (if d' = 1 then 0 else 1) ↔ z < 0 then 0 else 2 := by
  subst d'
  by_cases hzx : z = x
  · subst z
    rcases hd with rfl | rfl <;> cases b <;> cases c <;> rcases hr with rfl | rfl <;>
      norm_num at * <;> split_ifs at * <;> omega
  · simp only [if_neg hzx, add_zero]
    rw [ha]
    split_ifs <;> omega

private theorem vertical (s : St 0) (h : s.dir = (1,0) ∨ s.dir = (-1,0)) :
    (step s).dir.1 = 0 ∧ ((step s).pos.2 = s.pos.2 + 1 ∨ (step s).pos.2 = s.pos.2 - 1) := by
  rcases h with h | h <;> cases hb : s.black s.pos <;> simp [step, h, hb, sub_eq_add_neg]

-- The alternating sum is two modulo four precisely between edge zero and the current
-- incoming edges. Omit the origin to accommodate the north seed.
private theorem cut_info (d : ℤ × ℤ) (j : ℕ)
    (start : (d = (1,0) ∧ j = 0) ∨ (d = (0,1) ∧ j = 1)) (k : ℕ) :
    let s := st 0 d (j+2*k)
    let x : ℤ := @id ℤ s.pos.1
    let e := x + (if s.dir.1 = 1 then 0 else 1)
    (s.dir = (1,0) ∨ s.dir = (-1,0)) ∧
      ∀ z : ℤ, z ≠ 0 → (∑ y, if s.black ((z : ZMod 0),y) then (if y.val % 2 = 0 then (1:ℤ) else -1) else 0) % 4 =
        if z < e ↔ z < 0 then 0 else 2 := by
  induction k with
  | zero =>
    rcases start with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [st,id]
    · refine ⟨Or.inl rfl,?_⟩
      intro z hz
      have hw (y : ZMod 6) : (st 0 (0,1) (1+2*0)).black (z,y) = false := by
        have hn : ((z,y) : ZMod 0 × ZMod 6) ≠ 0 := fun h => hz (congrArg Prod.fst h)
        exact Function.update_of_ne hn _ _
      simp only [hw, Bool.false_eq_true, if_false,Finset.sum_const_zero]
      change 0 = if z < 1 + (if (1:ℤ) = 1 then 0 else 1) ↔ z < 0 then 0 else 2
      split_ifs <;> omega
  | succ k ih =>
    let s := st 0 d (j+2*k)
    have ht : st 0 d (j+2*(k+1)) = step (step s) := by
      rw [show j+2*(k+1) = j+2*k+1+1 by omega, st, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      rfl
    rw [ht]
    obtain ⟨hd, hi⟩ := ih
    have hd' : (step (step s)).dir = (1,0) ∨ (step (step s)).dir = (-1,0) := by
      rw [pair]
      split
      · rcases hd with hd | hd <;> simp [s, hd]
      · exact hd
    have h₁ := (move s).trans (by rw [(vertical s hd).1, add_zero])
    have h₂ := move (step s)
    rw [h₁] at h₂
    refine ⟨hd', ?_⟩
    · intro z hz
      let w (y : ZMod 6) := if y.val % 2 = 0 then (1:ℤ) else -1
      have hv : w (step s).pos.2 = -w s.pos.2 := by
        rcases (vertical s hd).2 with h | h <;> rw [h]
        · exact (show ∀ y : ZMod 6, w (y+1) = -w y by decide) _
        · exact (show ∀ y : ZMod 6, w (y-1) = -w y by decide) _
      have hh : s.dir.1 = 1 ∨ s.dir.1 = -1 := hd.imp (congrArg Prod.fst) (congrArg Prod.fst)
      have hh' : (step (step s)).dir.1 =
          if s.black s.pos = (step s).black (step s).pos then -s.dir.1 else s.dir.1 := by
        rw [pair]; split <;> rfl
      rw [sum_step w z (step s), sum_step w z s, h₁, h₂, hv]
      exact geom_cut _ z _ _ hh _ _ hh' _ _ (by unfold w; split <;> simp) (hi z hz)


open Finset

/-- The excess of right turns is the number of black squares. -/
theorem tally (d : ℤ × ℤ) (t : ℕ) :
    ∃ S : Finset (ZMod 0 × ZMod 6),
      (∀ q, q ∈ S ↔ (st 0 d t).black q = true) ∧
      (S.card : ℤ) = ∑ i ∈ range t,
        if (st 0 d i).black (st 0 d i).pos then (-1:ℤ) else 1 := by
  induction t with
  | zero => exact ⟨∅,by simp [st],by simp⟩
  | succ t ih =>
    obtain ⟨S,hS,e⟩ := ih
    obtain ⟨T,hT,p,_⟩ := paint (fun _ => True) _ _ hS
    refine ⟨T,?_,?_⟩
    · rw [st_succ]; exact hT
    · rw [sum_range_succ,← e]
      split_ifs at * <;> omega

private lemma two_sites : ∀ f : ZMod 6 → Bool,
    (∑ y, if f y then (if y.val % 2 = 0 then (1:ℤ) else -1) else 0) % 4 = 2 →
    2 ≤ (univ.filter fun y => f y = true).card := by decide +kernel

lemma charge (d : ℤ × ℤ) (j : ℕ)
    (start : (d = (1,0) ∧ j = 0) ∨ (d = (0,1) ∧ j = 1)) (k : ℕ) :
    let s := st 0 d (j+2*k)
    let x : ℤ := @id ℤ s.pos.1
    2*|x| ≤ (∑ i ∈ range (j+2*k),
      if (st 0 d i).black (st 0 d i).pos then (-1:ℤ) else 1) + 4 := by
  intro s x
  obtain ⟨S,supp,cnt⟩ := tally d (j+2*k)
  let e := x + (if s.dir.1 = 1 then 0 else 1)
  let W := (Ico (min e 0) (max e 0)).erase 0
  let rows (z : ℤ) := univ.filter fun y : ZMod 6 => s.black ((z:ZMod 0),y) = true
  have many : 2 * W.card ≤ S.card := by
    have big (z : ℤ) (hz : z ∈ W) : 2 ≤ (rows z).card := by
      have ne := ne_of_mem_erase hz
      have h := (cut_info d j start k).2 z ne
      have a := mem_Ico.mp (mem_of_mem_erase hz)
      change (∑ y, if s.black ((z:ZMod 0),y) then
        (if y.val % 2 = 0 then (1:ℤ) else -1) else 0) % 4 =
          if z < e ↔ z < 0 then 0 else 2 at h
      rw [if_neg (by omega : ¬ (z < e ↔ z < 0))] at h
      exact two_sites (fun y => s.black ((z:ZMod 0),y)) h
    let project : (Σ _ : ℤ, ZMod 6) → ZMod 0 × ZMod 6 := fun v => (v.1,v.2)
    have sub : (W.sigma rows).image project ⊆ S := by
      intro p hp
      obtain ⟨⟨z,y⟩,m,rfl⟩ := mem_image.mp hp
      exact (supp _).mpr (mem_filter.mp (mem_sigma.mp m).2).2
    have inj : Function.Injective project := by
      rintro ⟨z,y⟩ ⟨z',y'⟩ eq
      have ez : z = z' := congrArg Prod.fst eq
      have ey : y = y' := congrArg Prod.snd eq
      rw [ez,ey]
    have bd := card_le_card sub
    rw [card_image_of_injective _ inj,card_sigma] at bd
    exact le_trans (by simpa [mul_comm] using (sum_le_sum (f := fun _ => 2) (g := fun z => (rows z).card) big)) bd
  have left : (Ico (min e 0) (max e 0)).card ≤ W.card + 1 :=
    (card_le_card (show Ico (min e 0) (max e 0) ⊆ insert 0 W by
      intro z hz
      by_cases v : z = 0
      · exact mem_insert.mpr (Or.inl v)
      · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨v,hz⟩)))).trans (card_insert_le ..)
  rw [Int.card_Ico] at left
  rw [← cnt]
  unfold e at left
  split at left <;> rw [abs_eq_max_neg] <;> omega

/-- At horizontal arrivals each interior column costs at least two black cells.
The constant allows for an endpoint, the north seed and a single last flip. -/
theorem displacement (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1)) (t : ℕ) :
    2*|(@id ℤ (st 0 d t).pos.1)| ≤ (∑ i ∈ range t,
      if (st 0 d i).black (st 0 d i).pos then (-1:ℤ) else 1) + 5 := by
  by_cases ht : t = 0
  · subst t; rw [range_zero,sum_empty]; change 2 * |(0:ℤ)| ≤ 0 + 5; decide
  obtain ⟨j,u,v⟩ : ∃ j : ℕ, ((d = (1,0) ∧ j = 0) ∨ (d = (0,1) ∧ j = 1)) ∧ j ≤ t := by
    rcases hd with rfl | rfl
    · exact ⟨0,Or.inl ⟨rfl,rfl⟩,by omega⟩
    · exact ⟨1,Or.inr ⟨rfl,rfl⟩,by omega⟩
  let k := (t-j)/2
  have bd := charge d j u k
  dsimp only at bd
  rcases (show t = j+2*k ∨ t = j+2*k+1 by unfold k; omega) with e | e
  · rw [e]; omega
  · have h := (vertical _ (cut_info d j u k).1).1
    have a := move (st 0 d (j+2*k))
    rw [h,add_zero] at a
    rw [e,st_succ,sum_range_succ,a]
    split <;> omega

lemma parity (d : ℤ × ℤ) (t : ℕ) (p : ZMod 0 × ZMod 6) :
    (st 0 d t).black p = true ↔
      ((range t).filter (fun i => (st 0 d i).pos = p)).card % 2 = 1 := by
  induction t with
  | zero => rw [range_zero,filter_empty,card_empty]; simp [st]
  | succ t ih =>
    rw [st_succ,range_add_one,filter_insert]
    by_cases e : p = (st 0 d t).pos
    · subst p
      simp only [if_true,step,Function.update_self,card_insert_of_notMem
        (show t ∉ (range t).filter (fun i => (st 0 d i).pos = (st 0 d t).pos) by simp)]
      cases c : (st 0 d t).black (st 0 d t).pos <;> simp [c] at ih ⊢ <;> omega
    · simp [step,e,Ne.symm e,ih]

lemma turns (d : ℤ × ℤ) :
    let u := fun t : ℕ => ∑ i ∈ range t,
      if (st 0 d i).black (st 0 d i).pos then (-1:ℤ) else 1
    let v := fun z : ℤ => if z % 4 = 0 then d else if z % 4 = 1 then (d.2,-d.1)
      else if z % 4 = 2 then (-d.1,-d.2) else (-d.2,d.1)
    ∀ t, (st 0 d t).dir = v (u t) := by
  intro u v t
  induction t with
  | zero => simp [st,u,v]
  | succ t ih =>
    have inc : u (t+1) = u t + if (st 0 d t).black (st 0 d t).pos then (-1:ℤ) else 1 :=
      sum_range_succ _ _
    rw [st_succ,inc]
    simp only [step,ih]
    have h : u t % 4 = 0 ∨ u t % 4 = 1 ∨ u t % 4 = 2 ∨ u t % 4 = 3 := by omega
    cases b : (st 0 d t).black (st 0 d t).pos <;>
      rcases h with h|h|h|h <;> simp only [v,Bool.false_eq_true,if_false,if_true] <;>
      rw [Int.add_emod,h] <;> norm_num

private lemma restart (d : ℤ × ℤ) (p : ℕ) :
    let u := fun t : ℕ => ∑ i ∈ range t,
      if (st 0 d i).black (st 0 d i).pos then (-1:ℤ) else 1
    u p = 0 → ∀ i, u (p+i) = u i := by
  intro u zero
  obtain ⟨S,supp,cnt⟩ := tally d p
  have empty : S = ∅ := card_eq_zero.mp (by exact_mod_cast cnt.trans zero)
  let a := (st 0 d p).pos
  have rep (i : ℕ) : (st 0 d (p+i)).pos = (st 0 d i).pos + a ∧
      (st 0 d (p+i)).dir = (st 0 d i).dir ∧
      ∀ q, (st 0 d (p+i)).black (q+a) = (st 0 d i).black q := by
    induction i with
    | zero =>
      refine ⟨(zero_add a).symm,?_,?_⟩
      · have h := turns d p
        change (st 0 d p).dir = (fun z : ℤ => if z % 4 = 0 then d else if z % 4 = 1 then (d.2,-d.1)
          else if z % 4 = 2 then (-d.1,-d.2) else (-d.2,d.1)) (u p) at h
        rw [zero] at h
        exact h
      · intro q
        change (st 0 d p).black (q+a) = false
        have h := supp (q+a)
        simp [empty] at h
        exact h
    | succ i ih =>
      obtain ⟨hp,hd,hc⟩ := ih
      rw [← Nat.add_assoc,st_succ,st_succ]
      have he : (step (st 0 d (p+i))).dir = (step (st 0 d i)).dir := by
        simp only [step,hp,hd,hc]
      refine ⟨?_,he,?_⟩
      · let vec (w : ℤ × ℤ) : ZMod 0 × ZMod 6 := (w.1,w.2)
        change (st 0 d (p+i)).pos + vec (step (st 0 d (p+i))).dir =
          (st 0 d i).pos + vec (step (st 0 d i)).dir + a
        rw [hp,he,add_right_comm]
      · intro q
        by_cases h : q = (st 0 d i).pos
        · subst q; simp only [step,hp,Function.update_self,hc]
        · simp only [step,hp,Function.update_of_ne h,
            Function.update_of_ne (show q+a ≠ (st 0 d i).pos+a from fun e => h (add_right_cancel e)),hc]
  intro i
  induction i with
  | zero => simpa [show u 0 = 0 by simp [u]] using zero
  | succ i ih =>
    obtain ⟨hp,_,hc⟩ := rep i
    rw [← Nat.add_assoc]
    unfold u at *
    rw [sum_range_succ,sum_range_succ,ih,hp,hc]

/-- A balanced prefix makes the entire turn sequence periodic.
The displacement estimate rules out a white-to-white travelling wave. -/
theorem bounded_of_balance (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1)) (p : ℕ) (hp : 0 < p) :
    let u := fun t : ℕ => ∑ i ∈ range t,
      if (st 0 d i).black (st 0 d i).pos then (-1:ℤ) else 1
    u p = 0 → (Set.range (fun t : ℕ => (st 0 d t).pos.1)).Finite := by
  intro u zero
  let B := (range p).sup fun i => (u i).natAbs
  have bd (t : ℕ) : (u t).natAbs ≤ B := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases e : t < p
      · exact Finset.le_sup (f := fun i => (u i).natAbs) (mem_range.mpr e)
      · have eq : u (p+(t-p)) = u (t-p) := restart d p zero _
        rw [Nat.add_sub_of_le (le_of_not_gt e)] at eq
        rw [eq]
        exact ih _ (by omega)
  change (Set.range (fun t : ℕ => @id ℤ (st 0 d t).pos.1)).Finite
  apply (Set.finite_Icc (-(B:ℤ)-5) ((B:ℤ)+5)).subset
  rintro _ ⟨t,rfl⟩
  have h : 2*|(@id ℤ (st 0 d t).pos.1)| ≤ u t + 5 := displacement d hd t
  rw [abs_eq_max_neg] at h
  have h' := bd t
  exact Set.mem_Icc.mpr (by dsimp only; constructor <;> omega)

lemma path_formula (d : ℤ × ℤ) :
    let u := fun t : ℕ => ∑ i ∈ range t,
      if (st 0 d i).black (st 0 d i).pos then (-1:ℤ) else 1
    let v := fun z : ℤ => if z % 4 = 0 then d else if z % 4 = 1 then (d.2,-d.1)
      else if z % 4 = 2 then (-d.1,-d.2) else (-d.2,d.1)
    let P := fun (h : ℕ → ℤ) (t : ℕ) =>
      ∑ i ∈ range t, ((v (h (i+1))).1, ((v (h (i+1))).2 : ZMod 6))
    ∀ t, (st 0 d t).pos = P u t := by
  intro u v P t
  induction t with
  | zero => simp [P,st]; rfl
  | succ t ih =>
    have e : (st 0 d (t+1)).dir = v (u (t+1)) := turns d _
    rw [st_succ] at e ⊢
    let vec (w : ℤ × ℤ) : ZMod 0 × ZMod 6 := (w.1,w.2)
    change (st 0 d t).pos + vec (step (st 0 d t)).dir = _
    rw [e,ih]
    unfold P
    rw [sum_range_succ]
    rfl

/-- An infinite horizontal range is equivalent to strict positivity of the
right-minus-left turn count on every nonempty prefix. -/
theorem excess_iff : ∀ d : ℤ × ℤ, d = (1,0) ∨ d = (0,1) →
    ((Set.range (fun t : ℕ => (st 0 d t).pos.1)).Infinite ↔
      ∀ t : ℕ, 0 < t → 0 < ∑ i ∈ range t,
        if (st 0 d i).black (st 0 d i).pos then (-1:ℤ) else 1) := by
  intro d hd
  constructor
  · intro inf p hp
    obtain ⟨S,_,cnt⟩ := tally d p
    by_contra! bad
    exact inf (bounded_of_balance d hd p hp (by dsimp only; omega))
  · intro pos fin
    obtain ⟨p,hp,e⟩ := finite_return d hd fin
    obtain ⟨S,supp,cnt⟩ := tally d p
    have empty : S = ∅ := by
      ext q
      rw [supp,e]
      simp [st]
    have h := pos p hp
    rw [← cnt,empty,card_empty] at h
    simp at h

/-- This test only uses a one-dimensional walk. Its height modulo four
determines a unit vector and the collision rule compares prefix sums.
Uniqueness up to the given finite horizon proves necessity as well. -/
theorem walk_iff (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1)) :
    (Set.range (fun t : ℕ => (st 0 d t).pos.1)).Infinite ↔
    let v := fun z : ℤ => if z % 4 = 0 then d else if z % 4 = 1 then (d.2,-d.1)
      else if z % 4 = 2 then (-d.1,-d.2) else (-d.2,d.1)
    let P := fun (h : ℕ → ℤ) (t : ℕ) =>
      ∑ i ∈ range t, ((v (h (i+1))).1, ((v (h (i+1))).2 : ZMod 6))
    ∀ (h : ℕ → ℤ) (T : ℕ), 0 < T → h 0 = 0 →
      (∀ t < T, h (t+1) = h t +
        if ((range t).filter fun i => P h i = P h t).card % 2 = 1 then (-1:ℤ) else 1) →
      0 < h T := by
  rw [excess_iff d hd]
  let u := fun t : ℕ => ∑ i ∈ range t,
      if (st 0 d i).black (st 0 d i).pos then (-1:ℤ) else 1
  let v := fun z : ℤ => if z % 4 = 0 then d else if z % 4 = 1 then (d.2,-d.1)
      else if z % 4 = 2 then (-d.1,-d.2) else (-d.2,d.1)
  let P := fun (h : ℕ → ℤ) (t : ℕ) =>
      ∑ i ∈ range t, ((v (h (i+1))).1, ((v (h (i+1))).2 : ZMod 6))
  have rule (t : ℕ) : u (t+1) = u t +
      if ((range t).filter fun i => P u i = P u t).card % 2 = 1 then (-1:ℤ) else 1 := by
    have e := parity d t (st 0 d t).pos
    have g : ∀ j, (st 0 d j).pos = P u j := path_formula d
    have f : ((range t).filter fun i => (st 0 d i).pos = (st 0 d t).pos) =
        ((range t).filter fun i => P u i = P u t) := by
      apply filter_congr
      intro i _
      rw [g i,g t]; rfl
    rw [f] at e
    unfold u
    rw [sum_range_succ]
    simp only [e]
    rfl
  dsimp only
  constructor
  · intro pos h T ht zero stepH
    have agree (n : ℕ) (le : n ≤ T) : h n = u n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero => simpa [u] using zero
        | succ t =>
          have same (j : ℕ) (hj : j ≤ t) : P h j = P u j := by
            apply sum_congr rfl
            intro i hi
            have small := mem_range.mp hi
            rw [ih (i+1) (by omega) (by omega)]
          have f : ((range t).filter fun i => P h i = P h t) =
              ((range t).filter fun i => P u i = P u t) := by
            apply filter_congr
            intro i hi
            rw [same i (mem_range.mp hi).le,same t le_rfl]
          have hs : h (t+1) = h t +
              if ((range t).filter fun i => P h i = P h t).card % 2 = 1 then (-1:ℤ) else 1 :=
            stepH t le
          rw [hs,f,ih t (by omega) (by omega),rule]
    rw [agree T le_rfl]
    exact pos T ht
  · intro test t ht
    exact test u t ht (by simp [u]) fun i _ => rule i

/-- East seed. Up to the given finite horizon the height changes by
one, with sign determined by the parity of earlier prefix collisions. -/
def H1 : Prop :=
    let d : ℤ × ℤ := (1,0)
    let v := fun z : ℤ => if z % 4 = 0 then d else if z % 4 = 1 then (d.2,-d.1)
      else if z % 4 = 2 then (-d.1,-d.2) else (-d.2,d.1)
    let P := fun (h : ℕ → ℤ) (t : ℕ) =>
      ∑ i ∈ range t, ((v (h (i+1))).1, ((v (h (i+1))).2 : ZMod 6))
    ∀ (h : ℕ → ℤ) (T : ℕ), 0 < T → h 0 = 0 →
      (∀ t < T, h (t+1) = h t +
        if ((range t).filter fun i => P h i = P h t).card % 2 = 1 then (-1:ℤ) else 1) →
      0 < h T

/-- North seed. The quarter turns now start at (0,1), changing which
coordinate of the prefix sum is compared modulo six. -/
def H2 : Prop :=
    let d : ℤ × ℤ := (0,1)
    let v := fun z : ℤ => if z % 4 = 0 then d else if z % 4 = 1 then (d.2,-d.1)
      else if z % 4 = 2 then (-d.1,-d.2) else (-d.2,d.1)
    let P := fun (h : ℕ → ℤ) (t : ℕ) =>
      ∑ i ∈ range t, ((v (h (i+1))).1, ((v (h (i+1))).2 : ZMod 6))
    ∀ (h : ℕ → ℤ) (T : ℕ), 0 < T → h 0 = 0 →
      (∀ t < T, h (t+1) = h t +
        if ((range t).filter fun i => P h i = P h t).card % 2 = 1 then (-1:ℤ) else 1) →
      0 < h T

theorem necessary (escape : OMA.R_mo_199861_R1.H1) : H1 ∧ H2 :=
  ⟨(walk_iff (1,0) (Or.inl rfl)).mp escape.1,
    (walk_iff (0,1) (Or.inr rfl)).mp escape.2⟩

theorem main : H1 → H2 → OMA.R_mo_199861_R1.H1 := by
  intro east north
  exact ⟨(walk_iff (1,0) (Or.inl rfl)).mpr east,
    (walk_iff (0,1) (Or.inr rfl)).mpr north⟩

end OMA.R_mo_199861_R1_H1_R2
