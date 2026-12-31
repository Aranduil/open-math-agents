import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H2_R1_H3_R1
import Mathlib
/- 依据 Andres Aguilera 的 Lean 形式化修改、合并，
   A gap above one third in the balance constants of finite posets
   https://doi.org/10.5281/zenodo.25307968 (2026-12-16).
   Original contributions by Andres Aguilera. All rights reserved.
   下列局部修改适配 Lean 4.33.1。 -/
theorem idxOf_cons_eq {α : Type} [DecidableEq α] (y x : α) (w : List α) :
    (y::w).idxOf x = if y = x then 0 else w.idxOf x + 1 := by
  rw [List.idxOf_cons]
  by_cases e : y = x
  · simp [e]
  · simp [e, beq_eq_false_iff_ne.mpr e]

section
namespace Cover
def PrefixClosed (d : List Nat) (u : Nat) : Prop :=
  ∀ (i : Nat) (hi : i < d.length), u.testBit i = true →
    ∀ j, (d[i]).testBit j = true → j < i ∧ u.testBit j = true
def Legal (d : List Nat) (u : Nat) : Prop := u < 2 ^ d.length ∧ PrefixClosed d u
inductive Valid : List Nat → List Nat → Prop where
  | nil (d) : Valid d []
  | cons {d u us} (h : Legal d u) (t : Valid (d ++ [u]) us) : Valid d (u :: us)
def grow (acc : Nat × List Nat) (code : Nat) : Nat × List Nat :=
  (acc.1+1, acc.2 ++ ((acc.2.filter (fun v => code &&& v == code)).map
    (fun v => v ||| 2 ^ acc.1)))
def ideals (d : List Nat) : List Nat := (d.foldl grow (0,[0])).2
theorem rev_ind {P : List Nat → Prop} (d : List Nat) (z : P [])
    (s : ∀ a x, P a → P (a ++ [x])) : P d := by
  rw [← List.reverse_reverse d]
  generalize d.reverse = r
  induction r with
  | nil => exact z
  | cons x r ih => rw [List.reverse_cons]; exact s _ _ ih
theorem index (d : List Nat) : (d.foldl grow (0,[0])).1 = d.length := by
  induction d using rev_ind with
  | z => rfl
  | s a x ih => simp [List.foldl_append, grow, ih]
theorem grow_ideals (d : List Nat) (k : Nat) :
    ideals (d ++ [k]) = ideals d ++
      ((ideals d).filter (fun v => k &&& v == k)).map (fun v => v ||| 2 ^ d.length) := by
  simp only [ideals, List.foldl_append, List.foldl_cons, List.foldl_nil, grow, index]
theorem mod_keep (u n : Nat) (h : u.testBit n = false) :
    u % (2 ^ (n+1)) = u % (2 ^ n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases e : n = i
  · subst i; simp [h]
  · have eq : (i < n+1) = (i < n) := propext (by omega)
    simp [eq]
theorem mod_take (u n : Nat) (h : u.testBit n = true) :
    u % (2 ^ (n+1)) = u % (2 ^ n) ||| 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases e : n = i
  · subst i; simp [h]
  · have eq : (i < n+1) = (i < n) := propext (by omega)
    simp [eq,e]
theorem low_bits (d : List Nat) (u : Nat) (h : PrefixClosed d u) :
    u % 2 ^ d.length ∈ ideals d := by
  induction d using rev_ind with
  | z => simp [ideals, Nat.mod_one]
  | s a x ih =>
    have prev : PrefixClosed a u := by
      intro i hi hu j hj
      exact h i (by simp; omega) hu j (by rw [List.getElem_append_left hi]; exact hj)
    have old := ih prev
    rw [grow_ideals, List.mem_append]
    simp only [List.length_append, List.length_cons, List.length_nil]
    cases e : u.testBit a.length with
    | false => exact .inl (mod_keep u a.length e ▸ old)
    | true =>
      have test : x &&& (u % 2 ^ a.length) = x := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
        cases w : x.testBit j with
        | false => rfl
        | true =>
          have k := h a.length (by simp) e j (by
            rw [List.getElem_append_right (Nat.le_refl _)]
            simpa using w)
          simp [k.1,k.2]
      exact .inr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨old, beq_iff_eq.mpr test⟩,
          (mod_take u a.length e).symm⟩)
theorem legal_mem {d : List Nat} {u : Nat} (h : Legal d u) : u ∈ ideals d := by
  have a := low_bits d u h.2
  rw [Nat.mod_eq_of_lt h.1] at a
  exact a
end Cover
end

section
namespace Cover
inductive Kind where | minima | one | many
  deriving DecidableEq, Repr
structure Node where
  d : List Nat
  flag : Bool
  deriving DecidableEq, Repr
def root : Kind → Node
  | .minima => ⟨[0],true⟩
  | _ => ⟨[0,0,1],false⟩
def Many (r : List Nat) (b : Bool) (us : List Nat) : Prop :=
  match r with
  | [] => b = false ∧ 1 ∈ us
  | i::is =>
    if i = 1 then (b = true ↔ 1 ∈ is ++ us)
    else b = false ∧ 1 ∈ is ++ us
def Meaning (t : Kind) (n : Node) (us : List Nat) : Prop :=
  match t with
  | .minima => (n.flag = true ↔ 0 ∈ us)
  | .one => n.flag = false ∧ 0 ∉ us ∧ 1 ∉ us ∧ 2 ∉ us ∧
      3 ∈ n.d ++ us ∧ 5 ∈ n.d ++ us
  | .many => 3 ≤ n.d.length ∧ 0 ∉ us ∧ Many (n.d.drop 3) n.flag us
def choicesMany (r : List Nat) (b : Bool) (u : Nat) : List Bool :=
  if u = 0 then [] else
  match r with
  | [] => if u = 1 then [false,true] else [false]
  | i::_ => if i = 1 ∧ b = false ∧ u = 1 then [] else [b]
def choices (t : Kind) (n : Node) (u : Nat) : List Bool :=
  match t with
  | .minima => if u = 0 then (if n.flag then [true,false] else []) else [n.flag]
  | .one => if u = 0 ∨ u = 1 ∨ u = 2 then [] else [false]
  | .many => choicesMany (n.d.drop 3) n.flag u
def following (t : Kind) (n : Node) : List Node :=
  (ideals n.d).flatMap (fun u =>
    (choices t n u).map (fun b => ⟨n.d ++ [u], b⟩))
theorem many_step (r : List Nat) (b : Bool) (u : Nat) (us : List Nat)
    (hu : u ≠ 0) (h : Many r b (u::us)) :
    ∃ c ∈ choicesMany r b u, Many (r ++ [u]) c us := by
  cases r with
  | nil =>
    simp [Many] at h
    by_cases w : u = 1
    · subst u
      by_cases a : 1 ∈ us
      · exact ⟨true, by simp [choicesMany], by simp [Many,a]⟩
      · exact ⟨false, by simp [choicesMany], by simp [Many,a]⟩
    · have a : 1 ∈ us := h.2.resolve_left (Ne.symm w)
      exact ⟨false, by simp [choicesMany,hu,w], by simp [Many,w,a]⟩
  | cons i is =>
    have a : ¬(i = 1 ∧ b = false ∧ u = 1) := by
      intro hx
      obtain ⟨rfl,rfl,rfl⟩ := hx
      simp [Many] at h
    exact ⟨b,by simp [choicesMany,hu,a], by simpa [Many] using h⟩
theorem flag_step (t : Kind) (n : Node) (u : Nat) (us : List Nat)
    (h : Meaning t n (u::us)) :
    ∃ c ∈ choices t n u, Meaning t ⟨n.d ++ [u], c⟩ us := by
  cases t with
  | minima =>
    by_cases e : u = 0
    · subst u
      have b : n.flag = true := h.mpr (by simp)
      by_cases v : 0 ∈ us
      · exact ⟨true, by simp [choices,b], by simp [Meaning,v]⟩
      · exact ⟨false, by simp [choices,b], by simp [Meaning,v]⟩
    · exact ⟨n.flag, by simp [choices,e], by simpa [Meaning,Ne.symm e] using h⟩
  | one =>
    simp only [Meaning,List.mem_cons,not_or] at h
    obtain ⟨_,⟨a,aa⟩,⟨b,bb⟩,⟨c,cc⟩,d,e⟩ := h
    exact ⟨false,by simp [choices,Ne.symm a,Ne.symm b,Ne.symm c],rfl,aa,bb,cc,
      by simpa using d,by simpa using e⟩
  | many =>
    obtain ⟨a,b,c⟩ := h
    have hu : u ≠ 0 := by intro e; subst u; exact b (by simp)
    obtain ⟨v,hv,w⟩ := many_step _ _ _ _ hu c
    refine ⟨v,hv,by simp; omega,fun m => b (List.mem_cons.mpr (.inr m)),?_⟩
    rw [List.drop_append_of_le_length a]
    exact w
theorem follow {t : Kind} {n : Node} {u : Nat} {us : List Nat}
    (h : Meaning t n (u::us)) (hu : Legal n.d u) :
    ∃ c, (⟨n.d ++ [u],c⟩ : Node) ∈ following t n ∧ Meaning t ⟨n.d ++ [u],c⟩ us := by
  obtain ⟨b,hb,m⟩ := flag_step t n u us h
  exact ⟨b, List.mem_flatMap.mpr ⟨u,legal_mem hu,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,m⟩
end Cover
end

section
namespace Cover
structure Request where
  ban : List Nat
  need : List Nat
  deriving DecidableEq, Repr
def Absent (ban us : List Nat) : Prop := ∀ j ∈ ban, j ∉ us
def Present (need us : List Nat) : Prop := ∀ j ∈ need, j ∈ us
def Fits (r : Request) (us : List Nat) : Prop :=
  Absent r.ban us ∧ Present r.need us
def missing (l d : List Nat) : List Nat := l.filter (fun i => !(d.contains i))
theorem missing_mem {i : Nat} {l d : List Nat} :
    i ∈ missing l d ↔ i ∈ l ∧ i ∉ d := by
  simp [missing]
def baseMany (r : List Nat) (b : Bool) : Request :=
  match r with
  | [] => ⟨[0],[1]⟩
  | i::is =>
    if i = 1 ∧ b = false then ⟨[0,1],[]⟩ else ⟨[0],missing [1] is⟩
def base (t : Kind) (n : Node) : Request :=
  match t with
  | .minima => if n.flag then ⟨[],[0]⟩ else ⟨[0],[]⟩
  | .one => ⟨[0,1,2],missing [3,5] n.d⟩
  | .many => baseMany (n.d.drop 3) n.flag
theorem many_fits {r us : List Nat} {b : Bool} (h : Many r b us) (u : 0 ∉ us) :
    Fits (baseMany r b) us := by
  cases r with
  | nil => simp [Fits,baseMany,Absent,Present,u,h.2]
  | cons i is =>
    by_cases v : i = 1
    · subst i
      cases b
      · simp [Many] at h
        simp [Fits,baseMany,Absent,Present,u,h]
      · simp [Many] at h
        simp [Fits,baseMany,Absent,Present,u,missing_mem]
        grind
    · simp [Many,v] at h
      simp [Fits,baseMany,Absent,Present,u,v,missing_mem]
      grind
theorem base_fits {t : Kind} {n : Node} {us : List Nat} (h : Meaning t n us) :
    Fits (base t n) us := by
  cases t with
  | minima =>
    cases b : n.flag <;> simp [Meaning, b] at h <;> simp [base,b,Fits,Absent,Present,h]
  | one =>
    simp [Meaning] at h
    simp [base,Fits,Absent,Present,missing_mem]
    grind
  | many => exact many_fits h.2.2 h.2.1
def routine (ban need : List Nat) : List Request → Bool
  | [] => false
  | r::rs =>
    r.ban.all (fun i => ban.contains i) &&
    match missing r.need need with
    | [] => true
    | [a] => routine (a::ban) need rs
    | _ => false
theorem routine_hit {ban need us : List Nat} {rs : List Request}
    (b : Absent ban us) (e : Present need us)
    (ok : routine ban need rs = true) : ∃ r ∈ rs, Fits r us := by
  induction rs generalizing ban with
  | nil => contradiction
  | cons r rs ih =>
    rw [routine, Bool.and_eq_true] at ok
    have ban_ok : Absent r.ban us := by
      intro i v
      exact b i (List.contains_iff_mem.mp (List.all_eq_true.mp ok.1 _ v))
    by_cases good : Present r.need us
    · exact ⟨r,by simp,ban_ok,good⟩
    · have bad : ∃ i ∈ r.need, i ∉ us := by
        unfold Present at good
        exact Classical.byContradiction fun c =>
          good (fun i a => Classical.byContradiction fun h => c ⟨i,a,h⟩)
      obtain ⟨i,hi,hu⟩ := bad
      have mi : i ∈ missing r.need need := missing_mem.mpr ⟨hi,fun p => hu (e i p)⟩
      have right := ok.2
      cases w : missing r.need need with
      | nil => simp [w] at mi
      | cons a l =>
        cases l with
        | cons j l => simp [w] at right
        | nil =>
          simp [w] at mi right
          subst i
          have b' : Absent (a::ban) us := by
            intro j y
            rcases List.mem_cons.mp y with hj|hj
            · subst j; exact hu
            · exact b j hj
          obtain ⟨q,y,z⟩ := ih b' right
          exact ⟨q,List.mem_cons.mpr (.inr y),z⟩
end Cover
end

section
namespace Cover
inductive Plan where
  | reserve
  | leaf (n : Node) (rows : List Request)
  | split (children : List Plan)
inductive Found (n : Node) (r : Request) : Plan → Prop where
  | here {rs} (h : r ∈ rs) : Found n r (.leaf n rs)
  | child {cs c} (h : c ∈ cs) (s : Found n r c) : Found n r (.split cs)
def Reserved (t : Kind) (full : List Nat) : Prop :=
  t = .minima ∧ ∃ us, full = [0,0,1] ++ us ∧ 0 ∉ us
def Hit (t : Kind) (p : Plan) (full : List Nat) : Prop :=
  Reserved t full ∨ ∃ n r us, Found n r p ∧ full = n.d ++ us ∧ us ≠ [] ∧
    Meaning t n us ∧ Fits r us
def ready (t : Kind) (n : Node) (rows : List Request) : Bool :=
  let r := base t n
  routine r.ban r.need rows
def verify : Nat → Kind → Node → Plan → Bool
  | 0, _, _, _ => false
  | _+1, t, n, .reserve => decide (t = .minima ∧ n = ⟨[0,0,1],false⟩)
  | _+1, t, n, .leaf v rs => decide (n = v) && ready t n rs
  | h+1, t, n, .split cs =>
    let ns := following t n
    (ns.length == cs.length) &&
      (ns.zip cs).all (fun (v,c) => verify h t v c)
theorem zip_left {X Y : Type} {xs : List X} {ys : List Y} {x : X}
    (h : xs.length = ys.length) (hx : x ∈ xs) :
    ∃ y ∈ ys, (x,y) ∈ xs.zip ys := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hx
  have j : i < ys.length := by omega
  have k : i < (xs.zip ys).length := by rw [List.length_zip]; omega
  exact ⟨ys[i], List.getElem_mem j, List.mem_iff_getElem.mpr
    ⟨i,k,by rw [List.getElem_zip,e]⟩⟩
theorem descend {h : Nat} {t : Kind} {n a : Node} {cs : List Plan}
    (ok : verify (h+1) t n (.split cs) = true) (next : a ∈ following t n) :
    ∃ c ∈ cs, verify h t a c = true := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨p,hp,k⟩ := zip_left ok.1 next
  exact ⟨p,hp,ok.2 _ k⟩
theorem verify_sound {h : Nat} {t : Kind} {n : Node} {p : Plan} {us : List Nat}
    (ok : verify h t n p = true)
    (v : Valid n.d us) (m : Meaning t n us) (l : h ≤ us.length) :
    Hit t p (n.d ++ us) := by
  induction h generalizing n p us with
  | zero => contradiction
  | succ h ih =>
    cases p with
    | reserve =>
      simp only [verify,decide_eq_true_eq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact .inl ⟨rfl,us,rfl,by simpa [Meaning] using m⟩
    | leaf a rows =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨rfl,accept⟩ := ok
      have f := base_fits m
      obtain ⟨r,hp,b⟩ := routine_hit f.1 f.2 accept
      have nonempty : us ≠ [] := by intro e; simp [e] at l
      exact .inr ⟨n,r,us,.here hp,rfl,nonempty,m,b⟩
    | split cs =>
      cases us with
      | nil => simp at l
      | cons u us =>
        cases v with
        | cons step rest =>
          obtain ⟨b,hb,mb⟩ := follow m step
          obtain ⟨c,hc,vc⟩ := descend ok hb
          have r := ih vc rest mb (by simpa using l)
          change Hit t c ((n.d ++ [u]) ++ us) at r
          rw [List.append_assoc,List.singleton_append] at r
          rcases r with a|⟨w,z,ts,hz,e,nz,pz,fz⟩
          · exact .inl a
          · exact .inr ⟨w,z,ts,.child hc hz,e,nz,pz,fz⟩
def Covers (h : Nat) (t : Kind) (p : Plan) : Prop :=
  ∀ us, Valid (root t).d us → Meaning t (root t) us → h ≤ us.length →
    Hit t p ((root t).d ++ us)
theorem root_sound {h : Nat} {t : Kind} {p : Plan} (ok : verify h t (root t) p = true) :
    Covers h t p := fun _ v m l => verify_sound ok v m l
end Cover
end

section
namespace Cover
def Applies (t : Kind) (p : Plan) (full : List Nat) : Prop :=
  ∃ n r us, Found n r p ∧ full = n.d ++ us ∧ us ≠ [] ∧ Meaning t n us ∧ Fits r us
def Branches (m o v : Plan) (d : List Nat) : Prop :=
  Applies .minima m d ∨ Applies .one o d ∨ Applies .many v d
def UniqueChild (d : List Nat) : Prop :=
  ∀ tail, d = [0,0,1] ++ tail → 0 ∉ tail → 1 ∉ tail →
    2 ∉ tail ∧ 3 ∈ tail ∧ 5 ∈ tail
theorem suffix_valid {tail : List Nat} (v : Valid [0] (0::1::tail)) :
    Valid [0,0,1] tail := by
  cases v with
  | cons _ rest =>
    cases rest with
    | cons _ w => exact w
theorem unite {m o v : Plan} (cm : Covers 12 .minima m) (co : Covers 10 .one o)
    (cv : Covers 10 .many v) (us : List Nat) (legal : Valid [0] us)
    (other : 0 ∈ us) (long : 12 ≤ us.length) (special : UniqueChild (0::us)) :
    Branches m o v (0::us) := by
  have start : Meaning .minima (root .minima) us := by simp [Meaning,root,other]
  have first : Hit .minima m (0::us) := cm us legal start long
  rcases first with ⟨_,tail,e,h0⟩|r
  · have eq : us = 0::1::tail := (List.cons.inj e).2
    subst us
    have vp := suffix_valid legal
    have len : 10 ≤ tail.length := by simpa using long
    by_cases h : 1 ∈ tail
    · have b : Meaning .many (root .many) tail := by
        simp [Meaning,root,Many,h,h0]
      rcases cv tail vp b len with ⟨bad,_⟩|z
      · contradiction
      exact .inr (.inr z)
    · obtain ⟨h2,h3,h5⟩ := special tail rfl h0 h
      have b : Meaning .one (root .one) tail := by
        simp [Meaning,root,h,h0,h2,h3,h5]
      rcases co tail vp b len with ⟨bad,_⟩|z
      · contradiction
      exact .inr (.inl z)
  · exact .inl r
theorem starts (n a b c e : Nat) (sum : a + b + c = n) (ab : b ≤ a)
    (one : 3*a ≤ n) (two : 3*c ≤ n) (eab : e + b = a) :
    3*a = n ∧ 3*b = n ∧ 3*c = n ∧ e = 0 := by omega
theorem two_codes (a b k e f : Nat) (h : 3*a = 3*b)
    (left : k+e = a) (right : k+f = b) (connected : e+f ≠ 0) :
    e ≠ 0 ∧ f ≠ 0 := by omega
end Cover
end

section
namespace Cover
structure Topological (d : List Nat) : Prop where
  earlier : ∀ i (h : i < d.length), d[i] < 2 ^ i
  transitive : ∀ i (hi : i < d.length) j (hj : j < d.length), d[j].testBit i = true →
    ∀ k, d[i].testBit k = true → d[j].testBit k = true
theorem Topological.valid {xs ys : List Nat} (good : Topological (xs ++ ys)) :
    Valid xs ys := by
  induction ys generalizing xs with
  | nil => exact .nil _
  | cons u us ih =>
    have h : xs.length < (xs ++ u::us).length := by simp
    have e : (xs ++ u::us)[xs.length] = u := by
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    refine Valid.cons ⟨?_,?_⟩ (ih (xs := xs ++ [u]) (by simpa using good))
    · rw [← e]
      exact good.earlier _ h
    · intro i hi hu j hj
      have m : i < (xs ++ u::us).length := Nat.lt_trans hi h
      rw [← e] at hu ⊢
      have jtrue : (xs ++ u::us)[i].testBit j = true := by
        rw [List.getElem_append_left hi]
        exact hj
      refine ⟨?_, good.transitive i m _ h hu j jtrue⟩
      by_cases w : j < i
      · exact w
      · have ht := Nat.lt_of_lt_of_le (good.earlier i m)
          (Nat.pow_le_pow_right (by decide : 2 > 0) (show i ≤ j by omega))
        rw [Nat.testBit_lt_two_pow ht] at jtrue
        contradiction
structure Starts (tail : List Nat) where
  n : Nat
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  k : Nat
  i : Nat
  j : Nat
  all_words : a + b + c = n
  first_swap : e + b = a
  minority12 : 3*a ≤ n
  minority23 : 3*c ≤ n
  left : k+i = b
  right : k+j = c
  second : 2 ∈ tail → e ≠ 0
  after12 : i ≠ 0 → 3 ∈ tail
  after13 : j ≠ 0 → 5 ∈ tail
  joined : e+i+j ≠ 0
def CountInput (d : List Nat) : Prop :=
  ∀ tail, d = [0,0,1] ++ tail → 0 ∉ tail → 1 ∉ tail → Nonempty (Starts tail)
theorem toUnique {d} (counts : CountInput d) : UniqueChild d := by
  intro tail e m h
  obtain ⟨s⟩ := counts tail e m h
  have ab := s.first_swap
  have eq := starts _ _ _ _ _ s.all_words (by omega) s.minority12 s.minority23 ab
  have zero := eq.2.2.2
  have join := s.joined
  obtain ⟨i,j⟩ := two_codes _ _ _ _ _ (eq.2.1.trans eq.2.2.1.symm)
    s.left s.right (by omega)
  exact ⟨fun z => s.second z zero,s.after12 i,s.after13 j⟩
theorem combine {m o v : Plan} (cm : Covers 12 .minima m) (co : Covers 10 .one o)
    (cv : Covers 10 .many v) (d : List Nat) (legal : Topological d)
    (other : 0 ∈ d.drop 1) (long : 13 ≤ d.length) (special : UniqueChild d) :
    Branches m o v d := by
  cases d with
  | nil => simp at long
  | cons i l =>
    have w := legal.earlier 0 (by simp)
    simp at w
    have a : i = 0 := by omega
    subst i
    exact unite cm co cv l (Topological.valid (xs := [0]) legal) other (by simpa using long) special
end Cover
end

section
namespace Cover
def put (p i : Nat) : Nat := p ||| (2 ^ i)
theorem put_bit (p i j : Nat) : (put p i).testBit j =
    (p.testBit j || decide (i = j)) := by
  simp [put,Nat.testBit_or,Nat.testBit_two_pow]
def step (p : Nat) (g : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, c::cs =>
    (if p.testBit i = false ∧ c &&& p = c then g (put p i) else 0)
      + step p g (i+1) cs
def count (d : List Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, p => step p (count d k) 0 d
def invCount (d : List Nat) (i j : Nat) : Nat → Nat → Nat
  | 0, p => if p.testBit i then 0 else if p.testBit j then 1 else 0
  | k+1, p => if p.testBit i then 0 else
      if p.testBit j then count d (k+1) p
      else step p (invCount d i j k) 0 d
def Minority (d : List Nat) : Prop :=
  ∀ i j, i < j → j < d.length →
    3 * invCount d i j d.length 0 ≤ count d d.length 0
def pop (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pop p n + (if p.testBit n then 1 else 0)
theorem pop_same (p q n : Nat) (h : ∀ i, i < n → p.testBit i = q.testBit i) :
    pop p n = pop q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pop, pop, ih (fun i a => h i (by omega)), h n (by omega)]
theorem pop_put (p i n : Nat) : pop (put p i) n ≤ pop p n + 1 := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    rw [pop, pop, put_bit]
    by_cases h : i = n
    · have a : pop (put p i) n = pop p n := pop_same _ _ _ (by
        intro j b
        simp [put_bit,show i ≠ j by omega])
      rw [a]
      simp [h]
    · simp [h]
      omega
theorem all_pop {p n : Nat} (h : ∀ i, i < n → p.testBit i = true) :
    pop p n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pop, h n (by omega), ih (fun i a => h i (by omega))]
    simp
theorem first_hole {p n : Nat} (h : pop p n < n) :
    ∃ i, i < n ∧ p.testBit i = false ∧ ∀ j, j < i → p.testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : ∀ j, j < n → p.testBit j = true
    · refine ⟨n,by omega,?_,e⟩
      cases b : p.testBit n with
      | false => rfl
      | true => simp [pop,b,all_pop e] at h
    · have small : pop p n < n := by
        suffices a : pop p n ≤ n ∧ (pop p n = n → ∀ j, j < n → p.testBit j = true) by
          have b : pop p n ≠ n := fun c => e (a.2 c)
          omega
        clear e h ih
        induction n with
        | zero => simp [pop]
        | succ k y =>
          rw [pop]
          have t : (if p.testBit k then 1 else 0) ≤ (1 : Nat) := by split <;> omega
          refine ⟨by omega,?_⟩
          intro v j hj
          by_cases q : j = k
          · subst j
            cases b : p.testBit k <;> simp [b] at v ⊢
            omega
          exact y.2 (by omega) j (by omega)
      obtain ⟨i,hi,a,b⟩ := ih small
      exact ⟨i,by omega,a,b⟩
theorem enough (p c i : Nat) (h : c < 2 ^ i)
    (b : ∀ j, j < i → p.testBit j = true) : c &&& p = c := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases a : j < i
  · simp [b j a]
  · have u := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega : i ≤ j))
    simp [Nat.testBit_lt_two_pow u]
theorem step_ge (p : Nat) (g : Nat → Nat) (d : List Nat) (i j : Nat)
    (h : j < d.length) (a : p.testBit (i+j) = false) (b : d[j] &&& p = d[j]) :
    g (put p (i+j)) ≤ step p g i d := by
  induction d generalizing i j with
  | nil => simp at h
  | cons c cs ih =>
    rw [step]
    cases j with
    | zero =>
      simp only [Nat.add_zero] at a ⊢
      simp only [List.getElem_cons_zero] at b
      simp only [a,b,and_self,ite_true]
      omega
    | succ j =>
      have e : i + (j+1) = i+1+j := by omega
      rw [e] at a ⊢
      exact Nat.le_trans (ih (i+1) j (by simpa using h) a b) (Nat.le_add_left _ _)
theorem count_pos {d : List Nat} (t : Topological d) {p k : Nat}
    (h : k + pop p d.length ≤ d.length) : 0 < count d k p := by
  induction k generalizing p with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    obtain ⟨i,hi,off,on⟩ := first_hole (p := p) (n:=d.length) (by omega)
    have lower := step_ge p (count d k) d 0 i hi (by simpa) (enough _ _ i (t.earlier i hi) on)
    rw [Nat.zero_add] at lower
    have a := pop_put p i d.length
    exact Nat.lt_of_lt_of_le (ih (by omega)) lower
end Cover
end

section
namespace Cover
def scan (p : Nat) (g : Nat → List (List Nat)) : Nat → List Nat → List (List Nat)
  | _, [] => []
  | i, c::cs =>
    (if p.testBit i = false ∧ c &&& p = c then (g (put p i)).map (i :: ·) else [])
      ++ scan p g (i+1) cs
def words (d : List Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, p => scan p (words d k) 0 d
def orders (d : List Nat) : List (List Nat) := words d d.length 0
theorem mem_scan {p : Nat} {g : Nat → List (List Nat)} {l : List Nat} {i : Nat}
    {v : List Nat} : v ∈ scan p g i l ↔
      ∃ (j : Nat) (h : j < l.length) (w : List Nat),
        p.testBit (i+j) = false ∧ l[j] &&& p = l[j] ∧
        w ∈ g (put p (i+j)) ∧ v = (i+j)::w := by
  induction l generalizing i with
  | nil => simp [scan]
  | cons c cs ih =>
    rw [scan, List.mem_append, ih]
    constructor
    · rintro (a|⟨j,h,w,b,e,m,f⟩)
      · split at a
        · rename_i h
          obtain ⟨w,m,rfl⟩ := List.mem_map.mp a
          exact ⟨0,by simp,w,h.1,h.2,m,rfl⟩
        · simp at a
      · refine ⟨j+1,by simpa using h,w,?_⟩
        rw [show i+(j+1)=i+1+j by omega]
        exact ⟨b,e,m,f⟩
    · rintro ⟨j,h,w,b,e,m,f⟩
      cases j with
      | zero =>
        left
        change c &&& p = c at e
        rw [Nat.add_zero] at b f m
        rw [if_pos ⟨b,e⟩]
        exact List.mem_map.mpr ⟨w,m,f.symm⟩
      | succ j =>
        right
        rw [show i+(j+1)=i+1+j by omega] at b f m
        exact ⟨j,by simpa using h,w,b,e,m,f⟩
theorem scan_disjoint (p i : Nat) (g : Nat → List (List Nat)) (cs : List Nat)
    (u : List Nat) (a : u ∈ (g (put p i)).map (i :: ·)) (v : List Nat)
    (b : v ∈ scan p g (i+1) cs) : u ≠ v := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨j,_,r,_,_,_,rfl⟩ := mem_scan.mp b
  intro e
  have := (List.cons.inj e).1
  omega
theorem nodup_map_cons (i : Nat) {l : List (List Nat)} (h : l.Nodup) :
    (l.map (i :: ·)).Nodup := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons]
    have w := List.nodup_cons.mp h
    refine ⟨?_,ih w.2⟩
    intro m
    obtain ⟨v,hv,f⟩ := List.mem_map.mp m
    exact w.1 ((List.cons.inj f).2 ▸ hv)
theorem nodup_scan (p i : Nat) (g : Nat → List (List Nat)) (l : List Nat)
    (h : ∀ q, (g q).Nodup) : (scan p g i l).Nodup := by
  induction l generalizing i with
  | nil => simp [scan]
  | cons c cs ih =>
    rw [scan]
    split
    · exact List.nodup_append.mpr ⟨nodup_map_cons _ (h _),ih _,scan_disjoint _ _ _ _⟩
    · exact ih _
theorem nodup_words (d : List Nat) (k p : Nat) : (words d k p).Nodup := by
  induction k generalizing p with
  | zero => simp [words]
  | succ k ih => exact nodup_scan p 0 (words d k) d ih
theorem nodup_orders (d : List Nat) : (orders d).Nodup := nodup_words _ _ _
theorem length_scan (p i : Nat) (g : Nat → List (List Nat)) (l : List Nat) :
    (scan p g i l).length = step p (fun q => (g q).length) i l := by
  induction l generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [scan, List.length_append, step, ih]
    split <;> simp
theorem length_words (d : List Nat) (k p : Nat) :
    (words d k p).length = count d k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [words,length_scan,count]
    simp only [ih]
theorem length_orders (d : List Nat) : (orders d).length = count d d.length 0 :=
  length_words _ _ _
def WordOK (d : List Nat) (p : Nat) (w : List Nat) : Prop :=
  w.Nodup ∧ (∀ i ∈ w, i < d.length ∧ p.testBit i = false) ∧
  ∀ i ∈ w, ∀ h : i < d.length, ∀ j, d[i].testBit j = true →
    p.testBit j = true ∨ w.idxOf j < w.idxOf i
theorem included {c p : Nat} :
    c &&& p = c ↔ ∀ j, c.testBit j = true → p.testBit j = true := by
  constructor
  · intro a j b
    have e := congrArg (fun x : Nat => x.testBit j) a
    simpa [Nat.testBit_and,b] using e
  · intro a
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases h : c.testBit j with
    | false => rfl
    | true => simp [a j h]
theorem legal_cons {d w : List Nat} {p x : Nat} :
    WordOK d p (x::w) ↔
      ∃ h : x < d.length, p.testBit x = false ∧ d[x] &&& p = d[x] ∧ WordOK d (put p x) w := by
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨neq,nd⟩ := List.nodup_cons.mp a
    obtain ⟨h,off⟩ := b x (by simp)
    refine ⟨h,off,included.mpr ?_,nd,?_,?_⟩
    · intro j bj
      simpa using c x (by simp) h j bj
    · intro i hi
      have u := b i (by simp [hi])
      have v : x ≠ i := fun e => neq (e.symm ▸ hi)
      exact ⟨u.1,by simp [put_bit,u.2,v]⟩
    · intro i hi h j bj
      have v : x ≠ i := fun e => neq (e.symm ▸ hi)
      by_cases z : x = j
      · exact .inl (by simp [put_bit,z])
      · simpa [List.idxOf_cons,v,z,put_bit] using c i (by simp [hi]) h j bj
  · rintro ⟨h,off,e,a,b,c⟩
    have neq : x ∉ w := by
      intro hx
      have u := (b x hx).2
      simp [put_bit] at u
    refine ⟨List.nodup_cons.mpr ⟨neq,a⟩,?_,?_⟩
    · intro i m
      rcases List.mem_cons.mp m with rfl|a
      · exact ⟨h,off⟩
      · have u := b i a
        exact ⟨u.1,by have v := u.2; simp [put_bit] at v; exact v.1⟩
    · intro i m hi j bj
      rcases List.mem_cons.mp m with rfl|a
      · exact .inl (included.mp e j bj)
      have v : x ≠ i := fun f => neq (f.symm ▸ a)
      by_cases z : x = j
      · exact .inr (by simp [List.idxOf_cons,z,show j ≠ i by omega])
      simpa [List.idxOf_cons,v,z,put_bit] using c i a hi j bj
theorem mem_words {d v : List Nat} {k p : Nat} :
    v ∈ words d k p ↔ v.length = k ∧ WordOK d p v := by
  induction k generalizing v p with
  | zero =>
    cases v <;> simp [words,WordOK]
  | succ k ih =>
    rw [words,mem_scan]
    simp only [Nat.zero_add]
    constructor
    · rintro ⟨i,h,w,b,e,a,rfl⟩
      have t := ih.mp a
      exact ⟨by simp [t.1],legal_cons.mpr ⟨h,b,e,t.2⟩⟩
    · rintro ⟨l,a⟩
      cases v with
      | nil => simp at l
      | cons i w =>
        obtain ⟨h,b,e,g⟩ := legal_cons.mp a
        exact ⟨i,h,w,b,e,ih.mpr ⟨by simpa using l,g⟩,rfl⟩
theorem perm_of_size {v r : List Nat} (a : v.Nodup) (b : v ⊆ r)
    (c : v.length = r.length) : v.Perm r := by
  induction v generalizing r with
  | nil =>
    have u : r = [] := List.length_eq_zero_iff.mp c.symm
    rw [u]
  | cons i v ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp a
    have m : i ∈ r := b (by simp)
    have s : v ⊆ r.erase i := by
      intro j hj
      have t : j ≠ i := fun e => n (e ▸ hj)
      exact (List.mem_erase_of_ne t).mpr (b (by simp [hj]))
    have l : v.length = (r.erase i).length := by
      rw [List.length_erase_of_mem m,← c]
      simp
    exact (List.Perm.cons i (ih d s l)).trans (List.perm_cons_erase m).symm
def Extension (d w : List Nat) : Prop :=
  w.Perm (List.range d.length) ∧
  ∀ i (h : i < d.length) j, d[i].testBit j = true → w.idxOf j < w.idxOf i
theorem mem_orders {d w : List Nat} : w ∈ orders d ↔ Extension d w := by
  unfold orders
  rw [mem_words]
  constructor
  · rintro ⟨len,nd,ok,pre⟩
    have sub : w ⊆ List.range d.length := fun {i} m => List.mem_range.mpr (ok i m).1
    have perm := perm_of_size nd sub (by simpa using len)
    refine ⟨perm,?_⟩
    intro i hi j h
    have m := perm.symm.subset (List.mem_range.mpr hi)
    simpa using pre i m hi j h
  · rintro ⟨perm,pre⟩
    exact ⟨by simpa using perm.length_eq,perm.symm.nodup List.nodup_range,
      fun i m => ⟨List.mem_range.mp (perm.subset m),Nat.zero_testBit _⟩,
      fun i _ h j b => .inr (pre i h j b)⟩
end Cover
end

section
namespace Insert
open Cover
abbrev Word := List Nat
def carry : Nat → Word → Nat
  | p, [] => p
  | p, i::is => carry (put p i) is
theorem carry_append (p : Nat) (u v : Word) :
    carry p (u ++ v) = carry (carry p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih => exact ih _
theorem bit_carry (p : Nat) (w : Word) (i : Nat) :
    (carry p w).testBit i = true ↔ p.testBit i = true ∨ i ∈ w := by
  induction w generalizing p with
  | nil => simp [carry]
  | cons x w ih =>
    rw [carry, ih, put_bit]
    simp [or_assoc,eq_comm (a:=i) (b:=x)]
theorem word_append (d u v : Word) (p : Nat) :
    WordOK d p (u ++ v) ↔ WordOK d p u ∧ WordOK d (carry p u) v := by
  induction u generalizing p with
  | nil => simp [WordOK,carry]
  | cons x u ih =>
    rw [List.cons_append, legal_cons, legal_cons, carry]
    simp only [ih]
    constructor
    · rintro ⟨h,a,b,c,e⟩
      exact ⟨⟨h,a,b,c⟩,e⟩
    · rintro ⟨⟨h,a,b,c⟩,e⟩
      exact ⟨h,a,b,c,e⟩
theorem word_single (d : Word) (p x : Nat) :
    WordOK d p [x] ↔ ∃ h : x < d.length,
      p.testBit x = false ∧ ∀ j, d[x].testBit j = true → p.testBit j = true := by
  rw [legal_cons]
  simp [included,WordOK]
theorem earlier_bit {d : Word} (t : Topological d) {x : Nat} (h : x < d.length)
    {i : Nat} (b : d[x].testBit i = true) : i < x := by
  by_cases e : i < x
  · exact e
  have a := Nat.lt_of_lt_of_le (t.earlier _ h)
    (Nat.pow_le_pow_right (by decide) (by omega : x ≤ i))
  rw [Nat.testBit_lt_two_pow a] at b
  contradiction
def Named (n : Nat) (w : Word) : Prop := ∀ i ∈ w, i < n
def outside (n : Nat) (w : Word) : Word := w.filter (fun i => decide (n ≤ i))
def inside (n : Nat) (w : Word) : Word := w.filter (fun i => decide (i < n))
def mask (n : Nat) (w : Word) : Nat := carry 0 (inside n w)
@[simp] theorem mem_outside {n i : Nat} {w : Word} :
    i ∈ outside n w ↔ i ∈ w ∧ n ≤ i := by simp [outside]
@[simp] theorem mem_inside {n i : Nat} {w : Word} :
    i ∈ inside n w ↔ i ∈ w ∧ i < n := by simp [inside]
theorem mask_bit {n i : Nat} {w : Word} :
    (mask n w).testBit i = true ↔ i ∈ w ∧ i < n := by
  simp [mask,bit_carry]
theorem mask_small (n : Nat) (w : Word) : mask n w < 2 ^ n := by
  have eq : mask n w % 2 ^ n = mask n w := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases h : i < n
    · simp [h]
    · have off : (mask n w).testBit i ≠ true := fun e => h (mask_bit.mp e).2
      cases b : (mask n w).testBit i <;> simp_all
  rw [← eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem legal_mask {d w : Word} {n : Nat} (t : Topological d) (ok : WordOK d 0 w)
    (hn : n ≤ d.length) : Legal (d.take n) (mask n w) := by
  refine ⟨by simpa [List.length_take,Nat.min_eq_left hn] using mask_small n w,?_⟩
  intro i hi bi j bj
  obtain ⟨m,a⟩ := mask_bit.mp bi
  rw [List.getElem_take] at bj
  have b := earlier_bit t (Nat.lt_of_lt_of_le a hn) bj
  refine ⟨b,mask_bit.mpr ⟨?_,by omega⟩⟩
  have e := ok.2.2 i m _ j bj
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or] at e
  exact List.idxOf_lt_length_iff.mp
    (Nat.lt_of_lt_of_le e List.idxOf_le_length)
@[simp] theorem outside_append (n : Nat) (u v : Word) :
    outside n (u ++ v) = outside n u ++ outside n v := List.filter_append u v
theorem outside_named {n : Nat} {v : Word} (h : Named n v) :
    outside n v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i m
  have b := mem_outside.mp m
  exact Nat.not_lt_of_ge b.2 (h i b.1)
theorem named_of_outside {n : Nat} {v : Word} (h : outside n v = []) :
    Named n v := by
  intro x m
  apply Nat.lt_of_not_ge
  intro a
  have w := (mem_outside (n:=n) (w:=v)).mpr ⟨m,a⟩
  rw [h] at w
  contradiction
theorem inside_named {n : Nat} {v : Word} (h : Named n v) :
    inside n v = v := by
  apply List.filter_eq_self.mpr
  exact fun i hi => decide_eq_true (h i hi)
theorem mask_append {n x : Nat} (u : Word) {v : Word} (e : n ≤ x)
    (nv : Named n v) : mask n (u ++ x::v) = carry (mask n u) v := by
  unfold mask inside
  rw [List.filter_append, carry_append]
  simp [Nat.not_lt.mpr e]
  rw [show v.filter (fun i => decide (i<n)) = v from inside_named nv]
theorem outside_append_named {n x : Nat} (u : Word) {v : Word} (e : n ≤ x)
    (nv : Named n v) : outside n (u ++ x::v) = outside n u ++ [x] := by
  rw [outside_append]
  have z := outside_named nv
  unfold outside at *
  simp [e,z]
end Insert
end

section
namespace Insert
open Cover
theorem outside_big {n i : Nat} {w : Word} (h : n ≤ i) :
    outside n (i::w) = i :: outside n w := by simp [outside,h]
theorem outside_small {n i : Nat} {w : Word} (h : i < n) :
    outside n (i::w) = outside n w := by simp [outside,Nat.not_le.mpr h]
theorem split_last {n x : Nat} {w o : Word} (h : outside n w = o ++ [x]) :
    ∃ u v, w = u ++ x::v ∧ outside n u = o ∧ Named n v := by
  induction w generalizing o with
  | nil => simp [outside] at h
  | cons y w ih =>
    by_cases c : y < n
    · rw [outside_small c] at h
      obtain ⟨u,v,rfl,a,b⟩ := ih h
      exact ⟨y::u,v,rfl,by rw [outside_small c,a],b⟩
    rw [outside_big (Nat.le_of_not_gt c)] at h
    cases o with
    | nil =>
      obtain ⟨rfl,z⟩ := List.cons.inj h
      exact ⟨[],w,rfl,rfl,named_of_outside z⟩
    | cons i o =>
      obtain ⟨rfl,z⟩ := List.cons.inj h
      obtain ⟨u,v,rfl,a,b⟩ := ih z
      exact ⟨y::u,v,rfl,by rw [outside_big (Nat.le_of_not_gt c),a],b⟩
theorem split_inj {n x : Nat} (e : n ≤ x) {u v u' v' : Word}
    (a : Named n v) (b : Named n v') (h : u ++ x::v = u' ++ x::v') :
    u = u' ∧ v = v' := by
  rcases List.append_eq_append_iff.mp h with ⟨z,rfl,w⟩|⟨z,rfl,w⟩
  · cases z with
    | nil => simpa using w
    | cons i z =>
      have c := (List.cons.inj w).2
      have m := a x (by rw [c];simp)
      omega
  · cases z with
    | nil => simpa [eq_comm] using w
    | cons i z =>
      have c := (List.cons.inj w).2
      have m := b x (by rw [c];simp)
      omega
theorem agree_initial {n p q : Nat} {d v : Word} (t : Topological d)
    (b : Named n v) (eq : ∀ i, i < n → p.testBit i = q.testBit i) :
    WordOK d p v ↔ WordOK d q v := by
  simp only [WordOK]
  refine and_congr_right (fun _ => and_congr ?_ ?_)
  · exact forall_congr' (fun i => forall_congr' (fun m => by rw [eq i (b i m)]))
  · exact forall_congr' (fun i => forall_congr' (fun m => forall_congr' (fun hi =>
      forall_congr' (fun j => forall_congr' (fun h => by
        rw [eq j (Nat.lt_trans (earlier_bit t hi h) (b i m))])))))
theorem after_outside {d u v : Word} {n x : Nat} (t : Topological d) (big : n ≤ x)
    (b : Named n v) :
    WordOK d 0 (u ++ x::v) ↔ WordOK d 0 (u ++ [x]) ∧ WordOK d (mask n u) v := by
  rw [show u ++ x::v = (u ++ [x]) ++ v by simp,word_append]
  apply and_congr_right
  intro _
  apply agree_initial t b
  intro i hi
  rw [Bool.eq_iff_iff,bit_carry,mask_bit]
  simp [hi,show i ≠ x by omega]
def Prefix (d : Word) (n : Nat) (o : Word) (q : Nat) (w : Word) : Prop :=
  WordOK d 0 w ∧ outside n w = o ∧ mask n w = q
theorem extend_prefix {d o u v : Word} {n p q x : Nat}
    (t : Topological d) (big : n ≤ x)
    (a : Prefix d n o p u) (b : Named n v) (e : carry p v = q)
    (ok : WordOK d 0 (u ++ [x])) (step : WordOK d p v) :
    Prefix d n (o ++ [x]) q (u ++ x::v) := by
  obtain ⟨_,rfl,rfl⟩ := a
  exact ⟨(after_outside t big b).mpr ⟨ok,step⟩,outside_append_named _ big b,
    (mask_append _ big b).trans e⟩
theorem unextend {d o w : Word} {n q x : Nat} (t : Topological d) (big : n ≤ x)
    (a : Prefix d n (o ++ [x]) q w) :
    ∃ u v, w = u ++ x::v ∧ Prefix d n o (mask n u) u ∧ Named n v ∧
      WordOK d 0 (u ++ [x]) ∧ WordOK d (mask n u) v ∧ carry (mask n u) v = q := by
  obtain ⟨u,v,rfl,f,b⟩ := split_last a.2.1
  obtain ⟨ok,step⟩ := (after_outside t big b).mp a.1
  exact ⟨u,v,rfl,⟨((word_append _ _ _ _).mp ok).1,f,rfl⟩,b,ok,step,
    (mask_append _ big b).symm.trans a.2.2⟩
end Insert
end

section
namespace Insert
open Cover
variable {α β : Type}
theorem flat_eq {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons,h _ (by simp),ih (fun u m => h _ (by simp [m]))]
theorem flat_unique {l : List α} {f : α → List β}
    (nd : l.Nodup)
    (each : ∀ a ∈ l, (f a).Nodup)
    (apart : ∀ a ∈ l, ∀ b ∈ l, ∀ w ∈ f a, w ∈ f b → a = b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨nm,n⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨each _ (by simp),ih n
      (fun x u => each x (by simp [u]))
      (fun x u y v => apart x (by simp [u]) y (by simp [v])),?_⟩
    intro w m v r eq
    obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp r
    subst v
    exact nm ((apart a (by simp) b (by simp [hb]) w m hv).symm ▸ hb)
theorem map_unique {l : List α} {f : α → β}
    (h : l.Nodup) (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih nd (fun x u y v => inj x (by simp [u]) y (by simp [v]))⟩
    intro m
    obtain ⟨x,hx,e⟩ := List.mem_map.mp m
    exact nm ((inj x (by simp [hx]) a (by simp) e) ▸ hx)
theorem subset_length [BEq α] [LawfulBEq α] {l r : List α}
    (h : l.Nodup) (s : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp h
    have mem : a ∈ r := s (by simp)
    have sub : l ⊆ r.erase a := by
      intro b hb
      exact (List.mem_erase_of_ne (show b ≠ a from fun e => nm (e ▸ hb))).mpr
        (s (by simp [hb]))
    have p := ih nd sub
    rw [List.length_erase_of_mem mem] at p
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega
theorem same [BEq α] [LawfulBEq α] {l r : List α}
    (a : l.Nodup) (b : r.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    have e : r = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun x w => by have := (h x).mpr w;contradiction)
    rw [e]
  | cons i l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp a
    have m : i ∈ r := (h i).mp (by simp)
    have h' (x : α) : x ∈ l ↔ x ∈ r.erase i := by
      by_cases w : x = i
      · subst x
        exact iff_of_false u b.not_mem_erase
      rw [List.mem_erase_of_ne w,← h]
      simp [w]
    exact (List.Perm.cons i (ih v (b.erase _) h')).trans (List.perm_cons_erase m).symm
def pieces (d : Word) (n p : Nat) : List Word :=
  (List.range (n+1)).flatMap (fun k => words d k p)
def blocks (d : Word) (n p q : Nat) : List Word :=
  (pieces (d.take n) n p).filter (fun w => w.all (fun i => decide (i < n)) && decide (carry p w = q))
def Block (d : Word) (n p q : Nat) (w : Word) :=
  Named n w ∧ WordOK d p w ∧ carry p w = q
theorem nodup_blocks (d : Word) (n p q : Nat) : (blocks d n p q).Nodup := by
  apply List.Nodup.sublist List.filter_sublist
  apply flat_unique List.nodup_range (fun _ _ => nodup_words _ _ _)
  intro k a j b w m f
  exact (mem_words.mp m).1.symm.trans (mem_words.mp f).1
theorem named_ok {d w : Word} {n p : Nat} (a : Named n w) :
    WordOK (d.take n) p w ↔ WordOK d p w := by
  induction w generalizing p with
  | nil => simp [WordOK]
  | cons i w ih =>
    have u := a i (by simp)
    have v : Named n w := fun j m => a j (by simp [m])
    rw [legal_cons,legal_cons]
    constructor
    · rintro ⟨h,off,e,l⟩
      rw [List.getElem_take] at e
      exact ⟨_,off,e,(ih v).mp l⟩
    · rintro ⟨h,off,e,l⟩
      exact ⟨by rw [List.length_take];omega,off,by rw [List.getElem_take]; exact e,(ih v).mpr l⟩
theorem mem_blocks {d w : Word} {n p q : Nat} : w ∈ blocks d n p q ↔ Block d n p q w := by
  simp only [blocks, pieces, List.mem_filter, List.mem_flatMap, List.mem_range, mem_words,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k,_,_,ok⟩,b,e⟩
    exact ⟨b,(named_ok b).mp ok,e⟩
  · rintro ⟨b,ok,e⟩
    have l := subset_length (r:=List.range n) ok.1
      (fun {i} m => List.mem_range.mpr (b i m))
    rw [List.length_range] at l
    exact ⟨⟨_,Nat.lt_succ_iff.mpr l,rfl,(named_ok b).mpr ok⟩,b,e⟩
theorem block_same {d w : Word} {n p : Nat} (h : Block d n p p w) : w = [] := by
  cases w with
  | nil => rfl
  | cons i is =>
    have b := h.2.1.2.1 i (by simp)
    have m := (bit_carry p (i::is) i).mpr (.inr (by simp))
    rw [h.2.2,b.2] at m
    contradiction
end Insert
end

section
namespace Tercio
def ch : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | x+1, r+1 => ch x (r+1) + ch x r
@[simp] theorem ch_zero (x : Nat) : ch x 0 = 1 := by cases x <;> rfl
@[simp] theorem zero_ch_succ (r : Nat) : ch 0 (r+1) = 0 := by rfl
theorem pascal (x r : Nat) :
    ch (x+1) (r+1) = ch x (r+1) + ch x r := by rfl
theorem ch_nonneg (x r : Nat) : 0 ≤ ch x r := by
  induction x generalizing r with
  | zero => cases r <;> simp
  | succ x ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [pascal]
      exact Int.add_nonneg (ih _) (ih _)
theorem ch_large {x r : Nat} (h : x < r) : ch x r = 0 := by
  induction x generalizing r with
  | zero => cases r with
    | zero => omega
    | succ => rfl
  | succ x ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [pascal, ih (r:=r+1) (by omega), ih (r:=r) (by omega), Int.add_zero]
theorem ch_mul (x r : Nat) :
    ((r:Int)+1) * ch x (r+1) = ((x:Int) - r) * ch x r := by
  induction x generalizing r with
  | zero =>
    cases r <;> simp
  | succ x ih =>
    cases r with
    | zero =>
      rw [pascal, ch_zero, ch_zero]
      have h := ih 0
      simp only [ch_zero, Int.natCast_zero] at h ⊢
      simp only [Int.natCast_succ]
      grind
    | succ r =>
      have h := ih (r+1)
      have k := ih r
      rw [pascal, pascal]
      simp only [Int.natCast_succ] at *
      grind
theorem absorb (x r : Nat) (k : Int) :
    2*k*((r:Int)+1) * ch x (r+1) ≤
      ((r:Int)+1)*((r:Int)+2) * ch x (r+2) + k*(k+1)*ch x r := by
  have h := ch_mul x r
  have l := ch_mul x (r+1)
  simp only [Int.natCast_succ] at l
  let t : Int := (x:Int) - ((r:Int)+1) - k
  have a : 0 ≤ t * (t+1) := by
    by_cases b : 0 ≤ t
    · exact Int.mul_nonneg b (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have f := Int.mul_nonneg a (ch_nonneg x r)
  have e : ((r:Int)+1)*((r:Int)+2) * ch x (r+2) + k*(k+1)*ch x r -
           2*k*((r:Int)+1) * ch x (r+1) = t*(t+1)*ch x r := by
    dsimp [t]
    grind
  omega
theorem payment (x r : Nat) (k a b d : Int)
    (hk : 0 < k) (hd : 0 ≤ d)
    (ha : d*(k+1) ≤ 2*((r:Int)+1)*a)
    (hb : d*((r:Int)+2) ≤ 2*k*b) :
    d * ch x (r+1) ≤ a * ch x r + b * ch x (r+2) := by
  have p := Int.mul_le_mul_of_nonneg_left (absorb x r k) hd
  have q := Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg (show 0 ≤ k by omega) (ch_nonneg x r))
  have s := Int.mul_le_mul_of_nonneg_right hb
    (Int.mul_nonneg (show 0 ≤ (r:Int)+1 by omega) (ch_nonneg x (r+2)))
  have P : 0 < 2*k*((r:Int)+1) :=
    Int.mul_pos (Int.mul_pos (by decide) hk) (by omega)
  have H : 2*k*((r:Int)+1) * (d * ch x (r+1)) ≤
           2*k*((r:Int)+1) * (a * ch x r + b * ch x (r+2)) := by
    grind
  exact Int.le_of_mul_le_mul_left H P
def rangeSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => rangeSum n f + f n
theorem rangeSum_succ (n : Nat) (f : Nat → Int) :
    rangeSum (n+1) f = rangeSum n f + f n := rfl
theorem rangeSum_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : rangeSum n f = rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rangeSum, rangeSum, ih (fun i a => h i (by omega)), h n (by omega)]
theorem rangeSum_add (f g : Nat → Int) (n : Nat) :
    rangeSum n (fun i => f i + g i) = rangeSum n f + rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rangeSum, ih]
    omega
theorem rangeSum_move (f : Nat → Int) (n : Nat) :
    rangeSum (n+1) f = f 0 + rangeSum n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
    rw [rangeSum, ih, rangeSum_succ n (fun i => f (i+1))]
    omega
theorem rangeSum_zero (f : Nat → Int) (n : Nat) (hz : ∀ i, i < n → f i = 0) :
    rangeSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rangeSum, ih (fun j a => hz j (by omega)), hz n (by omega), Int.add_zero]
def transform (n x : Nat) (f : Nat → Int) :=
  rangeSum (n+1) (fun i => ch x i * f i)
theorem transform_zero (n : Nat) (f : Nat → Int) : transform n 0 f = f 0 := by
  unfold transform
  rw [rangeSum_move, rangeSum_zero _ n (by intro i _; simp)]
  simp
theorem transform_succ (n x : Nat) (f : Nat → Int) (h : f (n+1) = 0) :
    transform n (x+1) f = transform n x f + transform n x (fun i => f (i+1)) := by
  unfold transform
  rw [rangeSum_move, rangeSum_move (fun i => ch x i * f i)]
  simp only [pascal, ch_zero, Int.one_mul, Int.add_mul]
  rw [rangeSum_add, rangeSum_succ n (fun i => ch x i * f (i+1))]
  rw [h]
  simp only [Int.mul_zero, Int.add_zero, Int.add_assoc]
end Tercio
end

section
namespace Tercio
inductive BPoly (K : Type) where
  | lit (c : Int)
  | plus (p q : BPoly K)
  | mark (k : K) (r : Nat) (p : BPoly K)
namespace BPoly
variable {K : Type}
def eval (z : K → Nat) : BPoly K → Int
  | lit a => a
  | plus p q => eval z p + eval z q
  | mark k r p => ch (z k) r * eval z p
def foldPoly : Nat → (Nat → BPoly K) → BPoly K
  | 0, _ => lit 0
  | n+1, f => plus (foldPoly n f) (f n)
theorem eval_foldPoly (z : K → Nat) (n : Nat) (f : Nat → BPoly K) :
    eval z (foldPoly n f) = rangeSum n (fun i => eval z (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [foldPoly, eval, rangeSum, ih]
variable [DecidableEq K]
def axis (k : K) (b : Bool) (z : K → Nat) (j : K) : Nat :=
  if j = k then (if b then z j + 1 else 0) else z j
def step (k : K) (b : Bool) : BPoly K → BPoly K
  | lit a => lit a
  | plus p q => plus (step k b p) (step k b q)
  | mark _ 0 p => step k b p
  | mark j (r+1) p =>
    let q := step k b p
    if j = k then (if b then plus (mark j (r+1) q) (mark j r q) else lit 0)
    else mark j (r+1) q
theorem eval_step (k : K) (b : Bool) (p : BPoly K) (z : K → Nat) :
    eval z (step k b p) = eval (axis k b z) p := by
  induction p with
  | lit => rfl
  | plus p q hp hq => simp only [step, eval, hp, hq]
  | mark j r p hp =>
    cases r with
    | zero => simp [step, eval, hp]
    | succ r =>
      by_cases h : j = k
      · subst j
        cases b <;> simp [step, eval, hp, axis, pascal, Int.add_mul]
      · simp [step, eval, hp, axis, h]
theorem axis_onto (k : K) (z : K → Nat) : ∃ b y, z = axis k b y := by
  cases h : z k with
  | zero =>
    refine ⟨false, z, ?_⟩
    funext j
    by_cases hj : j = k <;> simp [axis, hj, h]
  | succ n =>
    refine ⟨true, fun j => z j - (if j = k then 1 else 0), ?_⟩
    funext j
    by_cases hj : j = k <;> simp [axis, hj, h]
inductive Move : BPoly K → BPoly K → Prop where
  | refl (p) : Move p p
  | symm {p q} (h : Move p q) : Move q p
  | trans {p q r} (h : Move p q) (i : Move q r) : Move p r
  | add {p q r s} (h : Move p q) (i : Move r s) : Move (plus p r) (plus q s)
  | mul (k r) {p q} (h : Move p q) : Move (mark k r p) (mark k r q)
  | commute (p q) : Move (plus p q) (plus q p)
  | assoc (p q r) : Move (plus (plus p q) r) (plus p (plus q r))
  | join (a b) : Move (plus (lit a) (lit b)) (lit (a+b))
  | zero (p) : Move (plus p (lit 0)) p
  | remove (k r) : Move (mark k r (lit 0)) (lit 0)
  | unit (k p) : Move (mark k 0 p) p
  | swap (k r j s p) : Move (mark k r (mark j s p)) (mark j s (mark k r p))
  | distrib (k r p q) : Move (mark k r (plus p q)) (plus (mark k r p) (mark k r q))
omit [DecidableEq K] in
theorem Move.sound {p q : BPoly K} (h : Move p q) (z : K → Nat) :
    eval z p = eval z q := by
  induction h <;> (try simp only [eval, ch_zero]) <;> grind
inductive Lower : ((K → Nat) → Prop) → BPoly K → Int → Prop where
  | lit {g t a} (h : t ≤ a) : Lower g (lit a) t
  | plus {g p q t u} (h : Lower g p t) (i : Lower g q u) :
      Lower g (plus p q) (t+u)
  | mark {g p} (k r) (h : Lower g p 0) : Lower g (mark k r p) 0
  | move {g p q t} (h : Move p q) (i : Lower g q t) : Lower g p t
  | pay {g} (j : K) (r : Nat) (k a b d : Int)
      (hk : 0 < k) (hd : 0 ≤ d)
      (ha : d*(k+1) ≤ 2*((r:Int)+1)*a)
      (hb : d*((r:Int)+2) ≤ 2*k*b) :
      Lower g (plus (mark j r (lit a))
        (plus (mark j (r+1) (lit (-d))) (mark j (r+2) (lit b)))) 0
  | vacuous {g p t} (a : ∀ z, ¬g z) : Lower g p t
  | forcedZero {g p} (j r) (a : ∀ z, g z → z j = 0) :
      Lower g (mark j (r+1) p) 0
  | split {g p t} (k : K)
      (s : ∀ b : Bool, Lower (fun z => g (axis k b z)) (step k b p) t) :
      Lower g p t
theorem Lower.sound {g : (K → Nat) → Prop} {p : BPoly K} {t : Int}
    (h : Lower g p t) (z : K → Nat) (hz : g z) : t ≤ eval z p := by
  induction h generalizing z with
  | lit h => exact h
  | plus _ _ hp hq => exact Int.add_le_add (hp _ hz) (hq _ hz)
  | mark j r _ hp => exact Int.mul_nonneg (ch_nonneg _ _) (hp z hz)
  | move h _ ih => rw [h.sound z]; exact ih z hz
  | pay j r k a b d hk hd ha hb =>
    have h := payment (z j) r k a b d hk hd ha hb
    simp only [eval]
    grind
  | vacuous a => exact False.elim (a z hz)
  | forcedZero j r a => simp [eval, a z hz]
  | split k _ ih =>
    obtain ⟨b, y, e⟩ := axis_onto k z
    subst z
    have H := ih b y hz
    rw [eval_step] at H
    exact H
end BPoly
end Tercio
end

section
namespace Tercio
variable {K S : Type}
def total : List S → (S → Int) → Int
  | [], _ => 0
  | j::js, f => f j + total js f
theorem total_add (s : List S) (f g : S → Int) :
    total s (fun j => f j + g j) = total s f + total s g := by
  induction s with
  | nil => simp [total]
  | cons j js ih => simp only [total, ih]; omega
theorem total_mul (s : List S) (c : Int) (f : S → Int) :
    total s (fun j => c * f j) = c * total s f := by
  induction s with
  | nil => simp [total]
  | cons j js ih => simp only [total, ih, Int.mul_add]
theorem total_congr (s : List S) {f g : S → Int}
    (h : ∀ j, f j = g j) : total s f = total s g := by rw [funext h]
theorem total_zero (s : List S) {f : S → Int} (h : ∀ j, f j = 0) : total s f = 0 := by
  induction s with
  | nil => rfl
  | cons j js ih => simp only [total, h, ih, Int.add_zero]
theorem total_nonneg (s : List S) {f : S → Int} (h : ∀ j, 0 ≤ f j) :
    0 ≤ total s f := by
  induction s with
  | nil => exact Int.le_refl _
  | cons j js ih => exact Int.add_nonneg (h j) ih
structure Vec (S : Type) where
  u : S → Int
  v : S → Int
theorem Vec.ext {x y : Vec S} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; congr
def Vec.add (x y : Vec S) : Vec S := ⟨fun j => x.u j + y.u j, fun j => x.v j + y.v j⟩
def Vec.zero : Vec S := ⟨fun _ => 0, fun _ => 0⟩
theorem Vec.zero_add (x : Vec S) : Vec.add .zero x = x := by
  apply Vec.ext <;> funext j <;> simp [add, zero]
structure Table (K S : Type) where
  states : List S
  top : S
  n : Nat
  rank : S → Nat
  active : K → S → Bool
  up : S → S → Bool
  e : S → S → Int
  cost : S → S → Int
  rate : S → Int
  top_active : ∀ k, active k top = true
  height : ∀ j, rank j ≤ n
  rise : ∀ j h, up j h = true → rank j < rank h
  gate : ∀ k j, active k j = true → 0 < rank j
namespace Table
variable (A : Table K S)
def E (k : K) (x : Vec S) : Vec S :=
  ⟨fun j => if A.active k j then x.u j else 0,
   fun j => if A.active k j then x.v j else 0⟩
def diag (k : K) (x : Vec S) (h : S) : Int :=
  if A.active k h then A.rate h * x.u h else 0
def count (k : K) (x : Vec S) (h j : S) : Int :=
  if A.active k j && A.up j h then A.e j h * x.u j else 0
def score (k : K) (x : Vec S) (h j : S) : Int :=
  if A.active k j && A.up j h then
    A.e j h * (x.v j + A.rate j * x.u j) + A.cost j h * x.u j
  else 0
def N (k : K) (x : Vec S) : Vec S :=
  ⟨fun h => total A.states (A.count k x h),
   fun h => A.diag k x h + total A.states (A.score k x h)⟩
def T (k : K) (x : Vec S) : Vec S := Vec.add (A.E k x) (A.N k x)
def run : List K → Vec S → Int
  | [], x => x.v A.top
  | k::ks, x => run ks (A.T k x)
def Later (k l : K) : Prop := ∀ j, A.active l j = true → A.active k j = true
theorem later_refl (k : K) : A.Later k k := fun _ h => h
theorem E_add (k : K) (x y : Vec S) :
    A.E k (x.add y) = (A.E k x).add (A.E k y) := by
  apply Vec.ext <;> funext j <;> cases b : A.active k j <;> simp [E, Vec.add, b]
theorem N_add (k : K) (x y : Vec S) :
    A.N k (x.add y) = (A.N k x).add (A.N k y) := by
  apply Vec.ext
  · funext h
    change total A.states (A.count k (x.add y) h) =
      total A.states (A.count k x h) + total A.states (A.count k y h)
    rw [← total_add]
    apply total_congr
    intro j
    simp only [count, Vec.add]
    split <;> grind
  · funext h
    have d : A.diag k (x.add y) h = A.diag k x h + A.diag k y h := by
      cases b : A.active k h <;> simp [diag, Vec.add, b, Int.mul_add]
    have s : total A.states (A.score k (x.add y) h) =
        total A.states (A.score k x h) + total A.states (A.score k y h) := by
      rw [← total_add]
      apply total_congr
      intro j
      simp only [score, Vec.add]
      split <;> grind
    simp only [Vec.add, N] at d s ⊢
    omega
theorem T_add (k : K) (x y : Vec S) :
    A.T k (x.add y) = (A.T k x).add (A.T k y) := by
  unfold T
  rw [A.E_add, A.N_add]
  apply Vec.ext <;> funext j <;> simp only [Vec.add] <;> omega
theorem run_add (ks : List K) (x y : Vec S) :
    A.run ks (x.add y) = A.run ks x + A.run ks y := by
  induction ks generalizing x y with
  | nil => rfl
  | cons k ks ih => simp only [run, T_add, ih]
theorem run_zero (ks : List K) : A.run ks .zero = 0 := by
  have h := A.run_add ks .zero .zero
  rw [Vec.zero_add] at h
  omega
theorem T_proj (k l : K) (hkl : A.Later k l) (x : Vec S) :
    A.T l (A.E k x) = A.T l x := by
  have ue (j : S) (a : A.active l j = true) : (A.E k x).u j = x.u j := by
    simp [E, hkl j a]
  have ve (j : S) (a : A.active l j = true) : (A.E k x).v j = x.v j := by
    simp [E, hkl j a]
  have e : A.E l (A.E k x) = A.E l x := by
    apply Vec.ext <;> funext j <;> cases b : A.active l j <;> simp [E, b] <;> simp [hkl j b]
  have n : A.N l (A.E k x) = A.N l x := by
    apply Vec.ext
    · funext h
      apply total_congr
      intro j
      cases b : A.active l j <;> simp [count, b, ue]
    · funext h
      have d : A.diag l (A.E k x) h = A.diag l x h := by
        cases b : A.active l h <;> simp [diag, b, ue]
      simp only [N, d]
      congr 1
      apply total_congr
      intro j
      cases b : A.active l j <;> simp [score, b, ue, ve]
  simp only [T, e, n]
theorem run_proj (k : K) (ks : List K) (x : Vec S)
    (h : ∀ l ∈ ks, A.Later k l) : A.run ks (A.E k x) = A.run ks x := by
  cases ks with
  | nil => simp [run, E, A.top_active]
  | cons l ls => rw [run, A.T_proj k l (h l (by simp)), run]
theorem run_cons (k : K) (ks : List K) (x : Vec S)
    (h : ∀ l ∈ ks, A.Later k l) :
    A.run (k::ks) x = A.run ks x + A.run ks (A.N k x) := by
  rw [run, T, A.run_add, A.run_proj k ks x h]
end Table
end Tercio
end

section
namespace Tercio
variable {K S : Type}
def expand (z : K → Nat) : List K → List K
  | [] => []
  | k::ks => List.replicate (z k) k ++ expand z ks
theorem mem_expand {z : K → Nat} {ks : List K} {j : K}
    (h : j ∈ expand z ks) : j ∈ ks := by
  induction ks with
  | nil => simp [expand] at h
  | cons k ks ih =>
    rw [expand, List.mem_append] at h
    cases h with
    | inl a => exact List.mem_cons.mpr (.inl (List.mem_replicate.mp a).2)
    | inr a => exact List.mem_cons.mpr (.inr (ih a))
namespace Table
variable (A : Table K S)
def Thin (t : Nat) (x : Vec S) : Prop :=
  (∀ j, A.rank j < t → x.v j = 0) ∧ (∀ j, 0 < t → A.rank j ≤ t → x.u j = 0)
theorem thin_init (x : Vec S) : A.Thin 0 x := by
  constructor <;> intros <;> omega
theorem thin_step (k : K) {t : Nat} {x : Vec S} (p : A.Thin t x) :
    A.Thin (t+1) (A.N k x) := by
  have vanish (j : S) (a : A.active k j = true) (b : A.rank j ≤ t) : x.u j = 0 :=
    p.2 j (Nat.lt_of_lt_of_le (A.gate k j a) b) b
  constructor
  · intro h small
    have d : A.diag k x h = 0 := by
      unfold diag
      split
      · next a => rw [vanish h a (by omega), Int.mul_zero]
      · rfl
    simp only [N, d, Int.zero_add]
    apply total_zero
    intro j
    simp only [score, Bool.and_eq_true]
    split
    · next a =>
        have r := A.rise j h a.2
        rw [vanish j a.1 (by omega), p.1 j (by omega)]
        simp
    · rfl
  · intro h _ small
    apply total_zero
    intro j
    simp only [count, Bool.and_eq_true]
    split
    · next a =>
        have r := A.rise j h a.2
        rw [vanish j a.1 (by omega), Int.mul_zero]
    · rfl
theorem thin_zero {t : Nat} {x : Vec S} (p : A.Thin t x) (h : A.n < t) :
    x = Vec.zero := by
  apply Vec.ext
  · funext j
    exact p.2 j (by omega) (Nat.le_trans (A.height j) (Nat.le_of_lt h))
  · funext j
    exact p.1 j (Nat.lt_of_le_of_lt (A.height j) h)
def prod : List K → Vec S → Vec S
  | [], x => x
  | k::ks, x => prod ks (A.N k x)
theorem thin_prod (ks : List K) {t : Nat} {x : Vec S} (p : A.Thin t x) :
    A.Thin (t + ks.length) (A.prod ks x) := by
  induction ks generalizing x t with
  | nil => exact p
  | cons k ks ih =>
    have h := ih (A.thin_step k p)
    rw [prod, List.length_cons, show t + (ks.length + 1) = t + 1 + ks.length by omega]
    exact h
theorem degree_bound (ks : List K) (x : Vec S) (h : A.n < ks.length) :
    A.prod ks x = Vec.zero := by
  apply A.thin_zero (A.thin_prod ks (A.thin_init x))
  omega
def powerN (k : K) (r : Nat) (x : Vec S) : Vec S :=
  A.prod (List.replicate r k) x
theorem power_zero (k : K) (x : Vec S) : A.powerN k 0 x = x := rfl
theorem power_succ (k : K) (r : Nat) (x : Vec S) :
    A.powerN k (r+1) x = A.powerN k r (A.N k x) := by
  simp only [powerN, List.replicate_succ, prod]
theorem power_vanish (k : K) (x : Vec S) : A.powerN k (A.n+1) x = .zero := by
  apply A.degree_bound
  simp
theorem block (k : K) (z : Nat) (ks : List K) (x : Vec S)
    (h : ∀ l ∈ ks, A.Later k l) :
    A.run (List.replicate z k ++ ks) x =
      transform A.n z (fun i => A.run ks (A.powerN k i x)) := by
  induction z generalizing x with
  | zero => rw [transform_zero]; rfl
  | succ z ih =>
    have ok : ∀ l ∈ List.replicate z k ++ ks, A.Later k l := by
      intro l a
      cases List.mem_append.mp a with
      | inl b =>
        rw [(List.mem_replicate.mp b).2]
        exact A.later_refl k
      | inr b => exact h l b
    rw [List.replicate_succ, List.cons_append, A.run_cons k _ x ok, ih, ih]
    rw [transform_succ _ _ _ (by rw [A.power_vanish, A.run_zero])]
    simp only [power_succ]
open BPoly
def build : List K → Vec S → BPoly K
  | [], x => lit (x.v A.top)
  | k::ks, x => foldPoly (A.n+1) (fun i => mark k i (build ks (A.powerN k i x)))
theorem eval_build (ks : List K) (h : ks.Pairwise A.Later) (x : Vec S) (z : K → Nat) :
    eval z (A.build ks x) = A.run (expand z ks) x := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    have p := List.pairwise_cons.mp h
    rw [expand, A.block k _ _ _ (fun l a => p.1 l (mem_expand a))]
    rw [build, eval_foldPoly, transform]
    apply rangeSum_congr
    intro i _
    rw [eval, ih p.2]
theorem certificate [DecidableEq K] (ks : List K) (h : ks.Pairwise A.Later) (x : Vec S)
    {g : (K → Nat) → Prop} {t : Int} (proof : Lower g (A.build ks x) t)
    (z : K → Nat) (hg : g z) : t ≤ A.run (expand z ks) x := by
  rw [← A.eval_build ks h]
  exact proof.sound z hg
end Table
end Tercio
end

section
namespace Tercio.Table
variable {K S : Type} {A : Table K S}
structure Potential (A : Table K S) where
  L : S → Int
  top_zero : L A.top = 0
  pos_e : ∀ j h, A.up j h = true → 0 ≤ A.e j h
  pos_rate : ∀ k j, A.active k j = true → 0 ≤ A.rate j
  local_bound : ∀ k j h, A.active k j = true → A.up j h = true →
    0 ≤ A.e j h * (A.rate j + L h - L j) + A.cost j h
namespace Potential
variable (D : Potential A)
def Safe (x : Vec S) (j : S) : Prop := 0 ≤ x.u j ∧ 0 ≤ x.v j + D.L j * x.u j
def Ready (k : K) (x : Vec S) : Prop := ∀ j, A.active k j = true → D.Safe x j
def All (x : Vec S) : Prop := ∀ j, D.Safe x j
theorem at_top {x : Vec S} (p : D.All x) : 0 ≤ x.v A.top := by
  have h := (p A.top).2
  simpa only [D.top_zero, Int.zero_mul, Int.add_zero] using h
theorem safe_add {x y : Vec S} {j : S} (hx : D.Safe x j) (hy : D.Safe y j) :
    D.Safe (x.add y) j := by
  refine ⟨Int.add_nonneg hx.1 hy.1, ?_⟩
  have h := Int.add_nonneg hx.2 hy.2
  simp only [Vec.add, Int.mul_add]
  omega
theorem safe_part {k : K} {x : Vec S} (p : D.Ready k x) (h j : S) :
    0 ≤ A.count k x h j ∧ 0 ≤ A.score k x h j + D.L h * A.count k x h j := by
  simp only [count, score, Bool.and_eq_true]
  split
  · next a =>
      have s := p j a.1
      have e := D.pos_e j h a.2
      have c := Int.mul_nonneg (D.local_bound k j h a.1 a.2) s.1
      have b := Int.mul_nonneg e s.2
      refine ⟨Int.mul_nonneg e s.1, ?_⟩
      grind
  · simp
theorem safe_N {k : K} {x : Vec S} (p : D.Ready k x) : D.All (A.N k x) := by
  intro h
  constructor
  · exact total_nonneg A.states (fun j => (D.safe_part p h j).1)
  · have d : 0 ≤ A.diag k x h := by
      unfold diag
      split
      · next a => exact Int.mul_nonneg (D.pos_rate k h a) (p h a).1
      · exact Int.le_refl _
    simp only [N, Int.add_assoc, ← total_mul, ← total_add]
    exact Int.add_nonneg d (total_nonneg A.states (fun j => (D.safe_part p h j).2))
theorem safe_E {k : K} {x : Vec S} (p : D.Ready k x) : D.All (A.E k x) := by
  intro j
  cases b : A.active k j with
  | false => simp [Safe, E, b]
  | true => simpa [Safe, E, b] using p j b
theorem safe_T {k : K} {x : Vec S} (p : D.Ready k x) : D.All (A.T k x) :=
  fun j => D.safe_add (D.safe_E p j) (D.safe_N p j)
theorem safe_prod {x : Vec S} (p : D.All x) (ks : List K) : D.All (A.prod ks x) := by
  induction ks generalizing x with
  | nil => exact p
  | cons k ks ih => exact ih (D.safe_N (fun j _ => p j))
theorem prune {k : K} {x : Vec S} (p : D.Ready k x) (ks : List K) :
    0 ≤ (A.prod (k::ks) x).v A.top := D.at_top (D.safe_prod (D.safe_N p) ks)
theorem safe_run {x : Vec S} (p : D.All x) (ks : List K) : 0 ≤ A.run ks x := by
  induction ks generalizing x with
  | nil => exact D.at_top p
  | cons k ks ih => exact ih (D.safe_T (fun j _ => p j))
end Potential
open BPoly
inductive Sparse (A : Table K S) : List K → Vec S → BPoly K → Prop where
  | last (x) : Sparse A [] x (lit (x.v A.top))
  | drop {x} (h : 0 ≤ x.v A.top) : Sparse A [] x (lit 0)
  | prune (D : Potential A) {ks x} (p : D.All x) : Sparse A ks x (lit 0)
  | high {ks} : Sparse A ks .zero (lit 0)
  | layer {k ks x} (f : Nat → BPoly K)
      (cert : ∀ i, i ≤ A.n → Sparse A ks (A.powerN k i x) (f i)) :
      Sparse A (k::ks) x (foldPoly (A.n+1) (fun i => mark k i (f i)))
  | move {p q ks x} (s : Sparse A ks x p) (e : Move p q) : Sparse A ks x q
theorem rangeSum_mono {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    rangeSum n f ≤ rangeSum n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    exact Int.add_le_add (ih (fun i a => h i (by omega))) (h n (by omega))
theorem Sparse.sound {ks : List K} {x : Vec S} {p : BPoly K} (s : Sparse A ks x p)
    (h : ks.Pairwise A.Later) (z : K → Nat) :
    eval z p ≤ A.run (expand z ks) x := by
  induction s with
  | last => exact Int.le_refl _
  | drop a => exact a
  | prune D safe => exact D.safe_run safe _
  | high => rw [A.run_zero]; exact Int.le_refl _
  | move _ e ih => rw [← e.sound]; exact ih h
  | @layer k ks x f _ ih =>
    have w := List.pairwise_cons.mp h
    rw [expand, A.block k _ _ _ (fun l a => w.1 l (mem_expand a))]
    rw [eval_foldPoly, transform]
    apply rangeSum_mono
    intro i hi
    exact Int.mul_le_mul_of_nonneg_left (ih i (by omega) w.2) (ch_nonneg _ _)
theorem sparse_positive [DecidableEq K] {ks : List K} {x : Vec S} {p : BPoly K}
    {g : (K → Nat) → Prop} (h : ks.Pairwise A.Later) (s : Sparse A ks x p)
    (c : Lower g p 1) (z : K → Nat) (hg : g z) :
    0 < A.run (expand z ks) x :=
  Int.lt_of_lt_of_le (by decide : (0:Int) < 1)
    (Int.le_trans (c.sound z hg) (s.sound h z))
end Tercio.Table
end

section
namespace Tercio.Table
variable {K S : Type} {A : Table K S}
theorem floor_bound {e b rate j h : Int} (he : 0 < e)
    (bound : j ≤ rate + (b / e + h)) : 0 ≤ e * (rate + h - j) + b := by
  have a := (Int.le_ediv_iff_mul_le he).mp (show j - rate - h ≤ b / e by omega)
  grind
def fromFloor (A : Table K S) (L : S → Int)
    (ht : L A.top = 0)
    (he : ∀ j h, A.up j h = true → 0 < A.e j h)
    (hr : ∀ k j, A.active k j = true → 0 ≤ A.rate j)
    (b : ∀ k j h, A.active k j = true → A.up j h = true →
      L j ≤ A.rate j + (A.cost j h / A.e j h + L h)) : Potential A :=
  ⟨L, ht, fun j h a => Int.le_of_lt (he j h a), hr,
   fun k j h a u => floor_bound (he j h u) (b k j h a u)⟩
structure Terminal (A : Table K S) : Prop where
  full : A.rank A.top = A.n
  free : A.rate A.top = 0
theorem Terminal.last (e : A.Terminal) (h : S) : A.up A.top h = false := by
  cases a : A.up A.top h with
  | false => rfl
  | true =>
    have u := A.rise A.top h a
    have v := A.height h
    rw [e.full] at u
    omega
theorem Terminal.full_step (e : A.Terminal) (k : K)
    (f : ∀ j, A.active k j = true → j = A.top) (x : Vec S) :
    (A.T k x).v A.top = x.v A.top := by
  have h : total A.states (A.score k x A.top) = 0 := by
    apply total_zero
    intro j
    cases b : A.active k j with
    | false => simp [score, b]
    | true => rw [f j b]; simp [score, e.last]
  simp [T, Vec.add, E, N, diag, e.free, A.top_active, h]
theorem Terminal.suffix (e : A.Terminal) (ks tail : List K)
    (f : ∀ k ∈ tail, ∀ j, A.active k j = true → j = A.top) (x : Vec S) :
    A.run (ks ++ tail) x = A.run ks x := by
  induction ks generalizing x with
  | cons k ks ih =>
    rw [List.cons_append, run, ih, run]
  | nil =>
    simp only [List.nil_append, run]
    induction tail generalizing x with
    | nil => rfl
    | cons l ls ih =>
      rw [run, ih (fun k a => f k (by simp [a]))]
      exact e.full_step l (f l (by simp)) x
namespace Potential
variable (D : Potential A)
include D
theorem counts {k : K} {x : Vec S} (p : ∀ j, 0 ≤ x.u j) :
    ∀ h, 0 ≤ (A.N k x).u h := by
  intro h
  apply total_nonneg
  intro j
  simp only [count, Bool.and_eq_true]
  split
  · next a => exact Int.mul_nonneg (D.pos_e j h a.2) (p j)
  · exact Int.le_refl _
theorem counts_prod (ks : List K) {x : Vec S} (p : ∀ j, 0 ≤ x.u j) :
    ∀ h, 0 ≤ (A.prod ks x).u h := by
  induction ks generalizing x with
  | nil => exact p
  | cons k ks ih => exact ih (D.counts p)
theorem safe_skip (e : A.Terminal) {k : K} {x : Vec S} (u : ∀ j, 0 ≤ x.u j)
    (p : ∀ j, A.active k j = true → j ≠ A.top → 0 ≤ x.v j + D.L j * x.u j) :
    D.All (A.N k x) := by
  intro h
  refine ⟨D.counts u h, ?_⟩
  have d : 0 ≤ A.diag k x h := by
    unfold diag
    split
    · next a => exact Int.mul_nonneg (D.pos_rate k h a) (u h)
    · exact Int.le_refl _
  simp only [N, Int.add_assoc, ← total_mul, ← total_add]
  apply Int.add_nonneg d
  apply total_nonneg
  intro j
  by_cases q : j = A.top
  · subst j
    simp [score, count, e.last]
  cases a : A.active k j with
  | false => simp [score, count, a]
  | true =>
    have s := p j a q
    simp only [score, count, a, Bool.true_and]
    split
    · next w =>
        have c := Int.mul_nonneg (D.local_bound k j h a w) (u j)
        have b := Int.mul_nonneg (D.pos_e j h w) s
        grind
    · simp
theorem prune_skip (e : A.Terminal) {k : K} {x : Vec S} (u : ∀ j, 0 ≤ x.u j)
    (p : ∀ j, A.active k j = true → j ≠ A.top → 0 ≤ x.v j + D.L j * x.u j)
    (ks : List K) : 0 ≤ (A.prod (k::ks) x).v A.top :=
  D.at_top (D.safe_prod (D.safe_skip e u p) ks)
end Potential
end Tercio.Table
end

section
namespace Tercio
variable {K S : Type}
theorem mem_expand_pos {z : K → Nat} {ks : List K} {j : K}
    (h : j ∈ expand z ks) : z j ≠ 0 := by
  induction ks with
  | nil => simp [expand] at h
  | cons k ks ih =>
    rw [expand, List.mem_append] at h
    cases h with
    | inl a =>
      obtain ⟨p, e⟩ := List.mem_replicate.mp a
      rw [e]
      exact p
    | inr a => exact ih a
namespace Table
variable {A : Table K S}
structure Masks (A : Table K S) where
  ok : K → K → Bool
  ordered : ∀ k j, ok k j = true → A.Later k j
namespace Masks
variable (M : Masks A)
def Chain (ks : List K) (z : K → Nat) : Prop :=
  ks.Pairwise (fun i j => z i ≠ 0 → z j ≠ 0 → M.ok i j = true)
def Holds (allow : K → Bool) (ks : List K) (z : K → Nat) : Prop :=
  ∀ j ∈ ks, z j ≠ 0 → allow j = true
def narrow (allow : K → Bool) (k : K) (i : Nat) (j : K) : Bool :=
  if i = 0 then allow j else allow j && M.ok k j
open BPoly
inductive Tree (M : Masks A) : (K → Bool) → List K → Vec S → BPoly K → Prop where
  | last {a x} : Tree M a [] x (lit (x.v A.top))
  | drop {a x} (ok : 0 ≤ x.v A.top) : Tree M a [] x (lit 0)
  | prune (D : Potential A) {a ks x} (p : D.All x) : Tree M a ks x (lit 0)
  | high {a ks} : Tree M a ks .zero (lit 0)
  | skip {a k ks x p} (blocked : a k = false) (s : Tree M a ks x p) :
      Tree M a (k::ks) x p
  | layer {a k ks x} (f : Nat → BPoly K)
      (cert : ∀ i, i ≤ A.n → Tree M (M.narrow a k i) ks (A.powerN k i x) (f i)) :
      Tree M a (k::ks) x (foldPoly (A.n+1) (fun i => mark k i (f i)))
  | move {a p q ks x} (s : Tree M a ks x p) (e : Move p q) : Tree M a ks x q
variable {M}
theorem Tree.sound {ks : List K} {x : Vec S} {p : BPoly K} {a : K → Bool}
    (s : Tree M a ks x p) (z : K → Nat) (h : M.Chain ks z) (u : Holds a ks z) :
    eval z p ≤ A.run (expand z ks) x := by
  induction s with
  | last => exact Int.le_refl _
  | drop w => exact w
  | prune D safe => exact D.safe_run safe _
  | high => rw [A.run_zero]; exact Int.le_refl _
  | move _ e ih => rw [← e.sound]; exact ih h u
  | @skip a k ks x p b _ ih =>
    have zero : z k = 0 := by
      by_cases w : z k = 0
      · exact w
      · have c := u k (by simp) w
        simp [c] at b
    rw [expand, zero, List.replicate_zero, List.nil_append]
    exact ih (List.pairwise_cons.mp h).2 (fun j t => u j (by simp [t]))
  | @layer a k ks x f _ ih =>
    have w := List.pairwise_cons.mp h
    have hu : Holds a ks z := fun j t => u j (by simp [t])
    rw [expand, eval_foldPoly]
    by_cases b : z k = 0
    · change transform A.n (z k) (fun i => eval z (f i)) ≤ _
      rw [b, transform_zero, List.replicate_zero, List.nil_append]
      exact ih 0 (Nat.zero_le _) w.2 (by simpa [Holds, narrow] using hu)
    · rw [A.block k _ _ _ (fun j t =>
        M.ordered k j (w.1 j (mem_expand t) b (mem_expand_pos t))), transform]
      apply rangeSum_mono
      intro i hi
      have left : Holds (M.narrow a k i) ks z := by
        intro j t v
        simp [narrow, hu j t v, w.1 j t b v]
      exact Int.mul_le_mul_of_nonneg_left (ih i (by omega) w.2 left) (ch_nonneg _ _)
theorem frontier_positive [DecidableEq K] {ks : List K} {x : Vec S} {p : BPoly K}
    (s : Tree M (fun _ => true) ks x p)
    (c : Lower (M.Chain ks) p 1) (z : K → Nat) (h : M.Chain ks z) :
    0 < A.run (expand z ks) x := by
  have b := s.sound z h (fun _ _ _ => rfl)
  have a := c.sound z h
  omega
theorem exterior_positive [DecidableEq K] {ks : List K} {x : Vec S} {p : BPoly K}
    (s : Tree M (fun _ => true) ks x p)
    (c : Lower (M.Chain ks) p 1) (z : K → Nat) (h : M.Chain ks z)
    (e : A.Terminal) (tail : List K)
    (f : ∀ k ∈ tail, ∀ j, A.active k j = true → j = A.top) :
    0 < A.run (expand z ks ++ tail) x := by
  rw [e.suffix _ _ f]
  exact frontier_positive s c z h
end Masks
end Table
end Tercio
end

section
namespace Tercio
variable {K S Z : Type}
def size (xs : List Int) : Int := xs.length
def mass (xs : List Int) : Int := total xs id
@[simp] theorem size_nil : size [] = 0 := rfl
@[simp] theorem size_cons (x : Int) (xs : List Int) :
    size (x::xs) = size xs + 1 := by simp [size]
@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_cons (x : Int) (xs : List Int) :
    mass (x::xs) = x + mass xs := rfl
theorem size_append (xs ys : List Int) : size (xs ++ ys) = size xs + size ys := by
  simp [size]
theorem mass_append (xs ys : List Int) : mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, mass_cons, ih, Int.add_assoc]
def charge (c : Int) (xs : List Int) : List Int := xs.map (fun x => x+c)
theorem size_charge (c : Int) (xs : List Int) : size (charge c xs) = size xs := by
  simp [size, charge]
theorem mass_charge (c : Int) (xs : List Int) : mass (charge c xs) = mass xs + c * size xs := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih =>
    change mass ((x+c) :: charge c xs) = _
    rw [mass_cons, mass_cons, size_cons, ih]
    grind
def joinCost (c : Int) (xs ys : List Int) : List Int :=
  xs.flatMap (fun x => charge (x+c) ys)
theorem size_joinCost (c : Int) (xs ys : List Int) :
    size (joinCost c xs ys) = size ys * size xs := by
  induction xs with
  | nil => simp [joinCost]
  | cons x xs ih =>
    change size (charge (x+c) ys ++ joinCost c xs ys) = _
    rw [size_append, size_charge, size_cons, ih]
    grind
theorem mass_joinCost (c : Int) (xs ys : List Int) :
    mass (joinCost c xs ys) =
      size ys * (mass xs + c * size xs) + mass ys * size xs := by
  induction xs with
  | nil => simp [joinCost]
  | cons x xs ih =>
    change mass (charge (x+c) ys ++ joinCost c xs ys) = _
    rw [mass_append, mass_charge, mass_cons, size_cons, ih]
    grind
theorem size_flat (zs : List Z) (f : Z → List Int) :
    size (zs.flatMap f) = total zs (fun j => size (f j)) := by
  induction zs with
  | nil => rfl
  | cons j zs ih => rw [List.flatMap_cons, size_append, ih, total]
theorem mass_flat (zs : List Z) (f : Z → List Int) :
    mass (zs.flatMap f) = total zs (fun j => mass (f j)) := by
  induction zs with
  | nil => rfl
  | cons j zs ih => rw [List.flatMap_cons, mass_append, ih, total]
def collect (xs : S → List Int) : Vec S :=
  ⟨fun j => size (xs j), fun j => mass (xs j)⟩
namespace Table
variable {A : Table K S}
structure Blocks (A : Table K S) where
  choices : S → S → List Int
  length_ok : ∀ j h, A.up j h = true → size (choices j h) = A.e j h
  cost_ok : ∀ j h, A.up j h = true → mass (choices j h) = A.cost j h
namespace Blocks
variable (B : Blocks A)
def strict (k : K) (xs : S → List Int) (h j : S) : List Int :=
  if A.active k j && A.up j h then joinCost (A.rate j) (xs j) (B.choices j h) else []
def step (k : K) (xs : S → List Int) (h : S) : List Int :=
  (if A.active k h then charge (A.rate h) (xs h) else []) ++
  A.states.flatMap (B.strict k xs h)
def histories : List K → (S → List Int) → List Int
  | [], xs => xs A.top
  | k::ks, xs => histories ks (B.step k xs)
theorem strict_count (k : K) (xs : S → List Int) (h j : S) :
    size (B.strict k xs h j) = A.count k (collect xs) h j := by
  simp only [strict, count, Bool.and_eq_true]
  split
  · next a => rw [size_joinCost, B.length_ok j h a.2]; rfl
  · rfl
theorem strict_mass (k : K) (xs : S → List Int) (h j : S) :
    mass (B.strict k xs h j) = A.score k (collect xs) h j := by
  simp only [strict, score, Bool.and_eq_true]
  split
  · next a => rw [mass_joinCost, B.length_ok j h a.2, B.cost_ok j h a.2]; rfl
  · rfl
theorem collect_step (k : K) (xs : S → List Int) :
    collect (B.step k xs) = A.T k (collect xs) := by
  apply Vec.ext
  · funext h
    change size (B.step k xs h) = _
    rw [step, size_append, size_flat]
    simp only [B.strict_count]
    cases a : A.active k h <;> simp [T, E, N, Vec.add, a, size_charge, collect]
  · funext h
    change mass (B.step k xs h) = _
    rw [step, mass_append, mass_flat]
    simp only [B.strict_mass]
    cases a : A.active k h <;> simp [T, E, N, diag, Vec.add, a, mass_charge, collect, Int.add_assoc]
theorem mass_histories (ks : List K) (xs : S → List Int) :
    mass (B.histories ks xs) = A.run ks (collect xs) := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih => rw [histories, ih, B.collect_step, run]
variable {M : Masks A}
open BPoly
theorem conditional [DecidableEq K] {ks : List K} {p : BPoly K} (xs : S → List Int)
    (s : Masks.Tree M (fun _ => true) ks (collect xs) p)
    (c : Lower (M.Chain ks) p 1) (z : K → Nat) (h : M.Chain ks z)
    (e : A.Terminal) (tail : List K)
    (f : ∀ k ∈ tail, ∀ j, A.active k j = true → j = A.top) :
    0 < mass (B.histories (expand z ks ++ tail) xs) := by
  rw [mass_histories]
  exact Masks.exterior_positive s c z h e tail f
end Blocks
end Table
end Tercio
end

section
namespace Tercio
variable {K S Z W I : Type}
theorem mass_perm {xs ys : List Int} (p : xs.Perm ys) : mass xs = mass ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [mass_cons, ih]
  | swap => simp only [mass_cons]; omega
  | trans _ _ h g => exact h.trans g
theorem mass_map (l : List W) (f : W → Int) : mass (l.map f) = total l f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, mass_cons, ih, total]
theorem total_ge (l : List W) (f : W → Int) (h : ∀ x ∈ l, 1 ≤ f x) :
    (l.length : Int) ≤ total l f := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    have a := h x (by simp)
    have b := ih (fun y p => h y (by simp [p]))
    simp only [total, List.length_cons, Int.natCast_succ]
    omega
theorem total_le (l : List W) {f g : W → Int} (h : ∀ x ∈ l, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih => exact Int.add_le_add (h x (by simp)) (ih (fun y p => h y (by simp [p])))
theorem interchange (l : List W) (r : List I) (f : I → W → Int) :
    total l (fun x => total r (fun i => f i x)) = total r (fun i => total l (f i)) := by
  induction r with
  | nil =>
    apply total_zero
    intro x
    rfl
  | cons i r ih =>
    simp only [total, total_add, ih]
theorem weighted_upper (l : List W) (r : List I) (f : I → W → Int)
    (weights : I → Int) (score : W → Int)
    (hw : ∀ i ∈ r, 0 ≤ weights i) (h : ∀ i ∈ r, total l (f i) ≤ 0)
    (rounding : ∀ x ∈ l, score x ≤ total r (fun i => weights i * f i x)) :
    total l score ≤ 0 := by
  have a := total_le l rounding
  rw [interchange l r (fun i x => weights i * f i x)] at a
  simp only [total_mul] at a
  apply Int.le_trans a
  suffices q : total r (fun i => weights i * total l (f i)) ≤
      total r (fun _ => 0) by
    rw [total_zero r (f := fun _ => 0) (fun _ => rfl)] at q
    exact q
  exact total_le r (fun i b => Int.mul_nonpos_of_nonneg_of_nonpos (hw i b) (h i b))
namespace Table
variable {A : Table K S} {M : Masks A}
open BPoly
structure Row (M : Masks A) [DecidableEq K] where
  blocks : Blocks A
  start : S → List Int
  types : List K
  poly : BPoly K
  terminal : Terminal A
  tree : Masks.Tree M (fun _ => true) types (collect start) poly
  sign : Lower (M.Chain types) poly 1
namespace Row
variable [DecidableEq K] (R : Row M)
def Allowed (w : List K) : Prop :=
  ∃ z tail, M.Chain R.types z ∧ (∀ k ∈ tail, ∀ j, A.active k j = true → j = A.top) ∧
    w = expand z R.types ++ tail
theorem positive {w : List K} (h : R.Allowed w) :
    0 < mass (R.blocks.histories w R.start) := by
  obtain ⟨z, tail, a, b, e⟩ := h
  subst w
  exact R.blocks.conditional R.start R.tree R.sign z a R.terminal tail b
theorem global_lower (orders : List Z) (words : Z → List K)
    (l : List W) (score : W → Int)
    (valid : ∀ o ∈ orders, R.Allowed (words o))
    (grouped : (l.map score).Perm
      (orders.flatMap (fun o => R.blocks.histories (words o) R.start))) :
    (orders.length : Int) ≤ total l score := by
  rw [← mass_map, mass_perm grouped, mass_flat]
  apply total_ge
  intro o h
  exact R.positive (valid o h)
theorem contradict (orders : List Z) (words : Z → List K)
    (l : List W) (score : W → Int) (nonempty : orders ≠ [])
    (valid : ∀ o ∈ orders, R.Allowed (words o))
    (grouped : (l.map score).Perm
      (orders.flatMap (fun o => R.blocks.histories (words o) R.start)))
    (r : List I) (f : I → W → Int) (weights : I → Int)
    (hw : ∀ i ∈ r, 0 ≤ weights i) (h : ∀ i ∈ r, total l (f i) ≤ 0)
    (rounding : ∀ x ∈ l, score x ≤ total r (fun i => weights i * f i x)) :
    False := by
  have lo := R.global_lower orders words l score valid grouped
  have hi := weighted_upper l r f weights score hw h rounding
  have len : 0 < orders.length := List.length_pos_iff.mpr nonempty
  omega
end Row
end Table
end Tercio
end

section
namespace Insert
open Cover
open Tercio
variable {K S : Type}
def InMask (p q : Nat) : Prop := ∀ i, p.testBit i = true → q.testBit i = true
def Requirement (d : Word) (n : Nat) (o : Word) (r : Nat) : Prop :=
  ∀ i, r.testBit i = true ↔ i < n ∧ ∃ x ∈ o, ∃ h : x < d.length, d[x].testBit i = true
structure Model (d : Word) (n : Nat) (A : Table K S) where
  ord : Topological d
  le : n ≤ d.length
  state : S → Nat
  req : K → Nat
  unique : ∀ j h, state j = state h → j = h
  complete : ∀ p, Legal (d.take n) p → (∃ k, InMask (req k) p) → ∃ j, state j = p
  nodup : A.states.Nodup
  all : ∀ j, j ∈ A.states
  top : ∀ i, (state A.top).testBit i = true ↔ i < n
  enabled : ∀ k j, A.active k j = true ↔ InMask (req k) (state j)
  move : ∀ j h, A.up j h = true ↔ j ≠ h ∧ InMask (state j) (state h)
def Next (d : Word) (n : Nat) (o : Word) (x : Nat) : Prop :=
  n ≤ x ∧ x ∉ o ∧ ∃ h : x < d.length, ∀ i, n ≤ i → d[x].testBit i = true → i ∈ o
def Has (d : Word) (n : Nat) (o : Word) : Prop :=
  ∃ w, WordOK d 0 w ∧ outside n w = o
theorem earlier_mem {d u : Word} (ok : WordOK d 0 u) {x : Nat} (m : x ∈ u)
    (h : x < d.length) {i : Nat} (b : d[x].testBit i = true) : i ∈ u := by
  have v := ok.2.2 x m h i b
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or] at v
  exact List.idxOf_lt_length_iff.mp (Nat.lt_of_lt_of_le v List.idxOf_le_length)
theorem prev_has {d o : Word} {n x : Nat} (w : Has d n (o ++ [x])) :
    Has d n o ∧ Next d n o x := by
  obtain ⟨v,a,e⟩ := w
  have big : n ≤ x := (mem_outside.mp (show x ∈ outside n v by rw [e];simp)).2
  obtain ⟨u,b,rfl,f,_⟩ := split_last e
  have p := (word_append _ _ _ _).mp a
  obtain ⟨h,off,bit,_⟩ := legal_cons.mp p.2
  refine ⟨⟨u,p.1,f⟩,big,?_,h,?_⟩
  · intro m
    rw [← f] at m
    have r := (bit_carry 0 u x).mpr (.inr (mem_outside.mp m).1)
    rw [off] at r
    contradiction
  · intro i hi bi
    have m := (bit_carry _ u i).mp (included.mp bit i bi)
    rw [← f]
    exact mem_outside.mpr ⟨m.resolve_left (by simp),hi⟩
namespace Model
variable {d u o : Word} {n x : Nat} {A : Table K S} (B : Model d n A)
theorem append_mask {k : K} (next : Next d n o x)
    (r : Requirement d n (o ++ [x]) (B.req k)) (a : Prefix d n o (mask n u) u) :
    WordOK d 0 (u ++ [x]) ↔ InMask (B.req k) (mask n u) := by
  obtain ⟨big,miss,h,seen⟩ := next
  obtain ⟨ok,out,_⟩ := a
  constructor
  · intro g i bi
    obtain ⟨hi,y,hy,b,c⟩ := (r i).mp bi
    have ym : y ∈ u ++ [x] := by
      rcases List.mem_append.mp hy with m|m
      · rw [← out] at m
        exact List.mem_append.mpr (.inl (mem_outside.mp m).1)
      · exact List.mem_append.mpr (.inr m)
    have z := earlier_mem g ym b c
    exact mask_bit.mpr ⟨by simpa [show i ≠ x by omega] using z,hi⟩
  · intro valid
    rw [word_append,word_single]
    refine ⟨ok,h,?_,?_⟩
    · cases z : (carry 0 u).testBit x with
      | false => rfl
      | true =>
        have m := (bit_carry 0 u x).mp z
        apply False.elim
        apply miss
        rw [← out]
        exact mem_outside.mpr ⟨m.resolve_left (by simp),big⟩
    · intro i bi
      apply (bit_carry _ _ _).mpr
      right
      by_cases small : i < n
      · have z := (r i).mpr ⟨small,x,by simp,h,bi⟩
        exact (mask_bit.mp (valid i z)).1
      · have m := seen i (by omega) bi
        rw [← out] at m
        exact (mem_outside.mp m).1
theorem append_iff {k : K} {j : S} (next : Next d n o x)
    (r : Requirement d n (o ++ [x]) (B.req k)) (a : Prefix d n o (B.state j) u) :
    WordOK d 0 (u ++ [x]) ↔ A.active k j = true := by
  rw [B.enabled,← a.2.2]
  exact B.append_mask next r ⟨a.1,a.2.1,rfl⟩
theorem moved {j h : S} {v : Word} (b : Block d n (B.state j) (B.state h) v)
    (e : j ≠ h) : A.up j h = true := by
  refine (B.move _ _).mpr ⟨e,?_⟩
  intro i hi
  rw [← b.2.2]
  exact (bit_carry _ _ _).mpr (.inl hi)
theorem state_exists {w : Word} (a : WordOK d 0 w)
    {k : K} (f : InMask (B.req k) (mask n w)) : ∃ j, B.state j = mask n w :=
  B.complete _ (legal_mask B.ord a B.le) ⟨k,f⟩
end Model
end Insert
end

section
namespace Insert
open Cover
open Tercio
variable {K S : Type} {d o : Word} {n x : Nat} {A : Table K S}
def splice (x : Nat) (us vs : List Word) : List Word :=
  us.flatMap (fun u => vs.map (fun v => u ++ x::v))
theorem mem_splice {us vs : List Word} {w : Word} :
    w ∈ splice x us vs ↔ ∃ u ∈ us, ∃ v ∈ vs, w = u ++ x::v := by
  simp [splice,eq_comm]
theorem nodup_splice {us vs : List Word} (big : n ≤ x)
    (a : us.Nodup) (b : vs.Nodup) (c : ∀ v ∈ vs, Named n v) :
    (splice x us vs).Nodup := by
  apply flat_unique a
  · intro u _
    apply map_unique b
    intro v _ w _ f
    simpa using f
  · intro u _ u' _ v h h'
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨s,t,e⟩ := List.mem_map.mp h'
    exact (split_inj big (c r m) (c s t) e.symm).1
namespace Model
variable (B : Model d n A)
def initial (h : S) : List Word := blocks d n 0 (B.state h)
def Pack (o : Word) (g : S → List Word) : Prop :=
  ∀ h, (g h).Nodup ∧ ∀ w, w ∈ g h ↔ Prefix d n o (B.state h) w
theorem packed : B.Pack [] B.initial := by
  intro h
  refine ⟨nodup_blocks _ _ _ _,?_⟩
  intro w
  rw [initial,mem_blocks]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨b,outside_named a,by rw [mask,inside_named a,c]⟩
  · rintro ⟨a,b,c⟩
    have e := named_of_outside b
    rw [mask,inside_named e] at c
    exact ⟨e,a,c⟩
def waiting (A : Table K S) (x : Nat) (k : K) (g : S → List Word) (h : S) : List Word :=
  if A.active k h then (g h).map (fun u => u ++ [x]) else []
def more (x : Nat) (k : K) (g : S → List Word) (h j : S) : List Word :=
  if A.active k j && A.up j h then splice x (g j) (blocks d n (B.state j) (B.state h)) else []
def advance (x : Nat) (k : K) (g : S → List Word) (h : S) : List Word :=
  waiting A x k g h ++ A.states.flatMap (B.more x k g h)
variable {j h : S} {k : K} {g : S → List Word} {w : Word}
theorem mem_wait : w ∈ waiting A x k g h ↔ A.active k h = true ∧
    ∃ u ∈ g h, w = u ++ [x] := by
  cases b : A.active k h <;> simp [waiting,b,eq_comm]
theorem mem_more : w ∈ B.more x k g h j ↔ A.active k j = true ∧ A.up j h = true ∧
    ∃ u ∈ g j, ∃ v, Block d n (B.state j) (B.state h) v ∧ w = u ++ x::v := by
  simp only [more,Bool.and_eq_true]
  split
  · next a => simp [mem_splice,mem_blocks,a.1,a.2]
  · next a => simp;grind
theorem same_source (big : n ≤ x) (ok : B.Pack o g)
    {i : S} {u u' v v' : Word} (m : u ∈ g j) (p : u' ∈ g i)
    (t : Named n v) (r : Named n v') (e : u ++ x::v = u' ++ x::v') : j = i := by
  have a := ((ok j).2 _ |>.mp m).2.2
  have b := ((ok i).2 _ |>.mp p).2.2
  rw [(split_inj big t r e).1] at a
  exact B.unique _ _ (a.symm.trans b)
theorem nodup_advance (big : n ≤ x) (ok : B.Pack o g) (k : K) (h : S) :
    (B.advance x k g h).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · unfold waiting
    split
    · exact map_unique (ok h).1 (by intro u _ v _ e;simpa using e)
    · simp
  · apply flat_unique B.nodup
    · intro j _
      unfold more
      split
      · exact nodup_splice big (ok j).1 (nodup_blocks _ _ _ _)
          (fun _ m => (mem_blocks.mp m).1)
      · simp
    · intro j _ i _ w p q
      obtain ⟨_,_,u,m,v,b,a⟩ := B.mem_more.mp p
      obtain ⟨_,_,u',m',v',b',a'⟩ := B.mem_more.mp q
      exact B.same_source big ok m m' b.1 b'.1 (a.symm.trans a')
  · intro w p w' q e
    subst w'
    obtain ⟨_,u,m,a⟩ := mem_wait.mp p
    obtain ⟨j,_,z⟩ := List.mem_flatMap.mp q
    obtain ⟨_,up,u',m',v',b',a'⟩ := B.mem_more.mp z
    have empty : Named n [] := by simp [Named]
    exact ((B.move _ _).mp up).1 (B.same_source big ok m' m b'.1 empty (a'.symm.trans a))
theorem pack_advance (now : Next d n o x) (r : Requirement d n (o ++ [x]) (B.req k))
    (ok : B.Pack o g) : B.Pack (o ++ [x]) (B.advance x k g) := by
  intro h
  refine ⟨B.nodup_advance now.1 ok k h,?_⟩
  intro w
  rw [advance,List.mem_append,List.mem_flatMap,mem_wait]
  constructor
  · rintro (⟨a,u,m,rfl⟩|⟨j,_,t⟩)
    · have p := ((ok h).2 u).mp m
      exact extend_prefix (v:=[]) B.ord now.1 p (by simp [Named]) rfl
        ((B.append_iff now r p).mpr a) (by simp [WordOK])
    · obtain ⟨a,_,u,m,v,b,rfl⟩ := B.mem_more.mp t
      have p := ((ok j).2 u).mp m
      exact extend_prefix B.ord now.1 p b.1 b.2.2 ((B.append_iff now r p).mpr a) b.2.1
  · intro a
    obtain ⟨u,v,rfl,p,b,f,l,e⟩ := unextend B.ord now.1 a
    obtain ⟨j,wj⟩ := B.state_exists p.1 ((B.append_mask now r p).mp f)
    rw [← wj] at p l e
    have uok := ((ok j).2 _).mpr p
    have active := (B.append_iff now r p).mp f
    have block : Block d n (B.state j) (B.state h) v := ⟨b,l,e⟩
    by_cases c : j = h
    · subst j
      rw [block_same block]
      exact .inl ⟨active,u,uok,rfl⟩
    · exact .inr ⟨j,B.all j,B.mem_more.mpr
        ⟨active,B.moved block c,u,uok,v,block,rfl⟩⟩
end Model
end Insert
end

section
namespace Insert
open Tercio
open Cover
variable {K S : Type} {d o : Word} {n x : Nat} {A : Table K S}
structure Tariff where
  rate : Nat → Int
  edge : Nat → Nat → Int
  mark : Nat → Int
  fixed : Int
namespace Tariff
variable (F : Tariff)
def fees (n : Nat) (p : Nat) : Word → Int
  | [] => 0
  | i::is =>
    if i < n then F.rate p + F.edge p i + fees n (put p i) is
    else F.rate p + fees n p is
def bill (n : Nat) (w : Word) : Int :=
  F.fixed + F.fees n 0 w + F.mark (carry 0 (w.takeWhile (fun i => decide (i < n))))
theorem fees_append (n p : Nat) (u v : Word) :
    F.fees n p (u ++ v) = F.fees n p u + F.fees n (carry p (inside n u)) v := by
  induction u generalizing p with
  | nil => simp [fees,inside,carry]
  | cons i u ih =>
    by_cases h : i < n
    · simp [fees,h,inside,carry,Int.add_assoc,ih]
    simp [fees,h,inside,Int.add_assoc,ih]
theorem mark_app (n : Nat) (u : Word) {x : Nat} (v : Word) (e : n ≤ x) :
    (u ++ x::v).takeWhile (fun i => decide (i < n)) =
      u.takeWhile (fun i => decide (i < n)) := by
  induction u with
  | nil => simp [Nat.not_lt.mpr e]
  | cons i u ih =>
    rw [List.cons_append,List.takeWhile_cons,List.takeWhile_cons]
    simp [ih]
theorem bill_app (u : Word) {x : Nat} (v : Word) (big : n ≤ x) :
    F.bill n (u ++ x::v) =
      F.fees n (mask n u) v + (F.bill n u + F.rate (mask n u)) := by
  unfold bill
  rw [mark_app n u v big,F.fees_append,fees,if_neg (Nat.not_lt.mpr big)]
  unfold mask
  omega
end Tariff
namespace Model
variable (B : Model d n A)
def beginScores (F : Tariff) (h : S) : List Int := (B.initial h).map (F.bill n)
def costs (F : Tariff) (j h : S) : List Int :=
  (blocks d n (B.state j) (B.state h)).map (F.fees n (B.state j))
structure Agrees (F : Tariff) : Prop where
  rate : ∀ j, A.rate j = F.rate (B.state j)
  count : ∀ j h, A.up j h = true → size (B.costs F j h) = A.e j h
  cost : ∀ j h, A.up j h = true → mass (B.costs F j h) = A.cost j h
variable (F : Tariff)
def asBlocks (a : B.Agrees F) : Table.Blocks A :=
  ⟨B.costs F, a.count, a.cost⟩
theorem scores_splice (a : B.Agrees F) {g : S → List Word} (p : B.Pack o g) (big : n ≤ x)
    (j h : S) :
    (splice x (g j) (blocks d n (B.state j) (B.state h))).map (F.bill n) =
    joinCost (A.rate j) ((g j).map (F.bill n)) (B.costs F j h) := by
  rw [splice,List.map_flatMap,joinCost,List.flatMap_map]
  apply flat_eq
  intro u m
  rw [charge,costs,List.map_map,List.map_map]
  have z := ((p j).2 u |>.mp m).2.2
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply,F.bill_app u _ big,z,a.rate]
theorem scores_step (a : B.Agrees F) {g : S → List Word} (p : B.Pack o g) (big : n ≤ x)
    (k : K) :
    (fun h => (B.advance x k g h).map (F.bill n)) =
    (B.asBlocks F a).step k (fun h => (g h).map (F.bill n)) := by
  funext h
  rw [advance,List.map_append,List.map_flatMap,Table.Blocks.step]
  congr 1
  · rw [waiting]
    split
    · rw [charge, List.map_map, List.map_map]
      apply List.map_congr_left
      intro u m
      have z := ((p h).2 u |>.mp m).2.2
      simp only [Function.comp_apply]
      rw [F.bill_app u [] big,z,a.rate,Tariff.fees]
      simp
    · rfl
  · apply flat_eq
    intro j _
    rw [more,Table.Blocks.strict]
    split
    · exact B.scores_splice F a p big j h
    · rfl
end Model
end Insert
end

section
namespace Insert
open Tercio
open Cover
variable {K S : Type} {d o : Word} {n x : Nat} {A : Table K S}
def Fibre (d : Word) (n : Nat) (o : Word) : List Word :=
  (orders d).filter (fun w => decide (outside n w = o))
theorem mem_fibre {w : Word} :
    w ∈ Fibre d n o ↔ w ∈ orders d ∧ outside n w = o := by
  simp [Fibre]
theorem nd_fibre (d : Word) (n : Nat) (o : Word) : (Fibre d n o).Nodup :=
  List.Nodup.sublist List.filter_sublist (nodup_orders d)
theorem orders_ok {w : Word} (h : w ∈ orders d) : WordOK d 0 w :=
  (mem_words.mp h).2
def Exterior (d : Word) (n : Nat) (o : Word) : Prop :=
  ∃ w, w ∈ orders d ∧ outside n w = o
theorem Exterior.has (a : Exterior d n o) : Has d n o := by
  obtain ⟨w,h,e⟩ := a
  exact ⟨w,orders_ok h,e⟩
theorem every_index {w : Word} (m : w ∈ orders d) {i : Nat} (hi : i < d.length) : i ∈ w :=
  (mem_orders.mp m).1.symm.subset (List.mem_range.mpr hi)
namespace Model
variable (B : Model d n A)
theorem fibre_iff (e : Exterior d n o) (w : Word) :
    w ∈ Fibre d n o ↔ Prefix d n o (B.state A.top) w := by
  rw [mem_fibre]
  constructor
  · rintro ⟨h,a⟩
    refine ⟨orders_ok h,a,?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff,mask_bit,B.top]
    exact ⟨And.right,fun b => ⟨every_index h (Nat.lt_of_lt_of_le b B.le),b⟩⟩
  · rintro ⟨ok,a,b⟩
    refine ⟨mem_words.mpr ⟨?_,ok⟩,a⟩
    have l := subset_length (r:=List.range d.length) ok.1
      (fun {i} m => List.mem_range.mpr (ok.2.1 i m).1)
    have sub : List.range d.length ⊆ w := by
      intro i hi
      by_cases named : i < n
      · have u := (B.top i).mpr named
        rw [← b] at u
        exact (mask_bit.mp u).1
      obtain ⟨v,t,z⟩ := e
      have m : i ∈ outside n v := mem_outside.mpr
        ⟨every_index t (List.mem_range.mp hi),by omega⟩
      rw [z,← a] at m
      exact (mem_outside.mp m).1
    have r := subset_length List.nodup_range sub
    rw [List.length_range] at l r
    omega
inductive Encoded : Word → List K → Prop where
  | start : Encoded [] []
  | next {o x k ks} (previous : Encoded o ks) (here : Requirement d n (o ++ [x]) (B.req k)) :
      Encoded (o ++ [x]) (ks ++ [k])
def hist (F : Tariff) (a : B.Agrees F) :
    List K → (S → List Int) → (S → List Int)
  | [], g => g
  | k::ks, g => hist F a ks ((B.asBlocks F a).step k g)
theorem hist_append (F : Tariff) (a : B.Agrees F) (ks : List K) (k : K) (g : S → List Int) :
    B.hist F a (ks ++ [k]) g = (B.asBlocks F a).step k (B.hist F a ks g) := by
  induction ks generalizing g with
  | nil => rfl
  | cons c cs ih => exact ih _
theorem hist_top (F : Tariff) (a : B.Agrees F) (ks : List K) (g : S → List Int) :
    B.hist F a ks g A.top = (B.asBlocks F a).histories ks g := by
  induction ks generalizing g with
  | nil => rfl
  | cons c cs ih => exact ih _
theorem assemble (F : Tariff) (a : B.Agrees F) {ks : List K}
    (m : Has d n o) (e : B.Encoded o ks) :
    ∃ g, B.Pack o g ∧ (fun h => (g h).map (F.bill n)) =
      B.hist F a ks (B.beginScores F) := by
  induction e with
  | start => exact ⟨B.initial,B.packed,rfl⟩
  | @next o x k ks _ r ih =>
    obtain ⟨prev,now⟩ := prev_has m
    obtain ⟨g,p,f⟩ := ih prev
    refine ⟨B.advance x k g,B.pack_advance now r p,?_⟩
    rw [B.scores_step F a p now.1, B.hist_append, f]
theorem fibre_histories (F : Tariff) (a : B.Agrees F) {ks : List K}
    (m : Exterior d n o) (e : B.Encoded o ks) :
    ((Fibre d n o).map (F.bill n)).Perm
      ((B.asBlocks F a).histories ks (B.beginScores F)) := by
  obtain ⟨g,p,f⟩ := B.assemble F a m.has e
  have h : (Fibre d n o).Perm (g A.top) := by
    refine same (nd_fibre _ _ _) (p A.top).1 ?_
    intro w
    exact (B.fibre_iff m w).trans ((p A.top).2 w).symm
  rw [← B.hist_top,← f]
  exact h.map _
theorem fibre_sum (F : Tariff) (a : B.Agrees F) {ks : List K}
    (m : Exterior d n o) (e : B.Encoded o ks) :
    total (Fibre d n o) (F.bill n) = A.run ks (collect (B.beginScores F)) := by
  rw [← mass_map,mass_perm (B.fibre_histories F a m e),Table.Blocks.mass_histories]
end Model
end Insert
end

section
namespace Cover
def NoCut (d : List Nat) : Prop :=
  ∃ c ∈ d.drop 3, c &&& 7 ≠ 7
theorem grab {d : List Nat} (i : Nat) (a : 3 ≤ i) (b : i < d.length) :
    d[i] ∈ d.drop 3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  exact List.mem_iff_getElem.mpr ⟨k,by rw [List.length_drop]; omega,List.getElem_drop⟩
theorem has_high {c : Nat} (h : 8 ≤ c) : ∃ i, 3 ≤ i ∧ c.testBit i = true := by
  apply Classical.byContradiction
  intro no
  have E : c % 2^3 = c := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases q : i < 3
    · simp [q]
    · cases e : c.testBit i with
      | false => simp
      | true => exact False.elim (no ⟨i,by omega,e⟩)
  have a := Nat.mod_lt c (by decide : 0 < 2 ^ 3)
  rw [E] at a
  omega
theorem inherits {d : List Nat} (t : Topological d)
    {i j : Nat} (a : i < d.length) (b : j < d.length) (u : d[j].testBit i = true)
    (e : d[i] &&& 7 = 7) : d[j] &&& 7 = 7 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have w := congrArg (fun x : Nat => x.testBit k) e
  simp only [Nat.testBit_and] at w ⊢
  cases v : Nat.testBit 7 k with
  | false => simp
  | true =>
    simp [v] at w
    simp [t.transitive i a j b u k w]
theorem small_code {d : List Nat} (t : Topological d) (c : NoCut d) :
    ∃ p ∈ d.drop 3, p < 7 := by
  apply Classical.byContradiction
  intro no
  have all (i : Nat) (hi : i < d.length) (b : 3 ≤ i) : d[i] &&& 7 = 7 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have lo : 7 ≤ d[i] := by
        by_cases e : d[i] < 7
        · exact False.elim (no ⟨_,grab i b hi,e⟩)
        · omega
      by_cases e : d[i] = 7
      · simp [e]
      obtain ⟨j,hj,bj⟩ := has_high (c:=d[i]) (by omega)
      have before : j < i := by
        by_cases q : j < i
        · exact q
        · have u := Nat.lt_of_lt_of_le (t.earlier i hi)
              (Nat.pow_le_pow_right (by decide) (by omega : i ≤ j))
          rw [Nat.testBit_lt_two_pow u] at bj
          contradiction
      have jn := Nat.lt_trans before hi
      exact inherits t jn hi bj (ih j before jn hj)
  obtain ⟨k,hk,h⟩ := c
  obtain ⟨i,bi,v⟩ := List.mem_iff_getElem.mp hk
  rw [List.getElem_drop] at v
  rw [← v] at h
  exact h (all _ _ (by omega))
def opening (tail : List Nat) : List Nat := 0::0::1::tail
theorem no_four_six {tail : List Nat} (t : Topological (opening tail))
    {c : Nat} (m : c ∈ tail) : c ≠ 4 ∧ c ≠ 6 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
  have a : 2 < (opening tail).length := by simp [opening]
  have b : 3+j < (opening tail).length := by simp [opening]; omega
  have w := t.transitive 2 a (3+j) b
  rw [List.getElem_drop' b] at w
  change tail[j].testBit 2 = true →
    ∀ k, Nat.testBit 1 k = true → tail[j].testBit k = true at w
  constructor <;> intro eq <;> rw [eq] at w <;>
    exact (by decide : (false : Bool) ≠ true) (w (by decide) 0 (by decide))
theorem extra_code {tail : List Nat} (t : Topological (opening tail))
    (c : NoCut (opening tail)) (a : 0 ∉ tail) (b : 1 ∉ tail) (e : 2 ∉ tail) :
    3 ∈ tail ∨ 5 ∈ tail := by
  obtain ⟨p,hp,lt⟩ := small_code t c
  change p ∈ tail at hp
  have r := no_four_six t hp
  have w : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by omega
  grind
end Cover
end

section
namespace Cover
theorem step_zero (p : Nat) (g : Nat → Nat) (i : Nat) {tail : List Nat}
    (h : ∀ c ∈ tail, c &&& p ≠ c) : step p g i tail = 0 := by
  induction tail generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [step]
    simp [h c (by simp), ih (i+1) (fun v b => h v (by simp [b]))]
theorem pop_zero (k : Nat) : pop 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pop, ih]
theorem pop_two (k : Nat) : pop 2 k ≤ 1 := by
  have a := pop_put 0 1 k
  rw [pop_zero] at a
  exact a
theorem pop_three (k : Nat) : pop 3 k ≤ 2 :=
  Nat.le_trans (pop_put 2 0 k) (Nat.succ_le_succ (pop_two k))
theorem pop_five (k : Nat) : pop 5 k ≤ 2 := by
  have a := pop_put 0 2 k
  rw [pop_zero] at a
  exact Nat.le_trans (pop_put 4 0 k) (Nat.succ_le_succ a)
theorem tail_positive {tail : List Nat} (t : Topological (opening tail))
    (p : Nat) (hp : p < 8) (m : p ∈ tail) (k : Nat)
    (h : k + pop p (opening tail).length + 1 ≤ (opening tail).length) :
    0 < step p (count (opening tail) k) 3 tail := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp m
  have u := Nat.lt_of_lt_of_le (show p < 2 ^ 3 from hp)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 3 j))
  have a := step_ge p (count (opening tail) k) tail 3 j hj
    (Nat.testBit_lt_two_pow u) (by rw [e]; simp)
  have w := pop_put p (3+j) (opening tail).length
  exact Nat.lt_of_lt_of_le (count_pos t (by omega)) a
theorem mass0 (tail : List Nat) (g : Nat → Nat) :
    step 0 g 0 (opening tail) = g 1 + g 2 + step 0 g 3 tail := by
  simp +decide [step,opening,put,Nat.add_assoc]
theorem mass1 (tail : List Nat) (g : Nat → Nat) :
    step 1 g 0 (opening tail) = g 3 + g 5 + step 1 g 3 tail := by
  simp +decide [step,opening,put,Nat.add_assoc]
theorem mass2 (tail : List Nat) (g : Nat → Nat) :
    step 2 g 0 (opening tail) = g 3 + step 2 g 3 tail := by
  simp +decide [step,opening,put]
theorem mass3 (tail : List Nat) (g : Nat → Nat) :
    step 3 g 0 (opening tail) = g 7 + step 3 g 3 tail := by
  simp +decide [step,opening,put]
theorem mass5 (tail : List Nat) (g : Nat → Nat) :
    step 5 g 0 (opening tail) = g 7 + step 5 g 3 tail := by
  simp +decide [step,opening,put]
theorem left_minor {tail : List Nat} (q : Minority (opening tail)) :
    3 * count (opening tail) (tail.length+2) 2 ≤
      count (opening tail) (tail.length+3) 0 := by
  have a := q 0 1 (by decide) (by simp [opening])
  change 3 * invCount (opening tail) 0 1 (tail.length+3) 0 ≤ _ at a
  rw [invCount] at a
  simp only [show Nat.testBit 0 0 = false by decide, show Nat.testBit 0 1 = false by decide,
    Bool.false_eq_true, ite_false, mass0] at a
  have e : invCount (opening tail) 0 1 (tail.length+2) 2 =
      count (opening tail) (tail.length+2) 2 := by rw [invCount]; rfl
  rw [e] at a
  change _ ≤ count (opening tail) (tail.length+3) 0 at a
  omega
theorem right_minor {tail : List Nat} (q : Minority (opening tail)) :
    3 * count (opening tail) (tail.length+1) 5 ≤
      count (opening tail) (tail.length+3) 0 := by
  have a := q 1 2 (by decide) (by simp [opening])
  change 3 * invCount (opening tail) 1 2 (tail.length+3) 0 ≤ _ at a
  rw [invCount] at a
  simp only [show Nat.testBit 0 1 = false by decide, show Nat.testBit 0 2 = false by decide,
    Bool.false_eq_true, ite_false, mass0] at a
  have e : invCount (opening tail) 1 2 (tail.length+2) 1 =
      step 1 (invCount (opening tail) 1 2 (tail.length+1)) 0 (opening tail) := by
    rw [invCount]; rfl
  rw [e, mass1] at a
  have f : invCount (opening tail) 1 2 (tail.length+1) 5 =
      count (opening tail) (tail.length+1) 5 := by rw [invCount]; rfl
  rw [f] at a
  change _ ≤ count (opening tail) (tail.length+3) 0 at a
  omega
theorem step_small {p c : Nat} (h : c &&& p = c) : c ≤ p := by
  have a : c &&& p ≤ p := Nat.and_le_right
  rw [h] at a
  exact a
theorem starts_data {s : List Nat} (t : Topological (opening s))
    (h : NoCut (opening s)) (q : Minority (opening s)) (a : 0 ∉ s) (b : 1 ∉ s) :
    Nonempty (Starts s) := by
  let d := opening s
  let n := s.length
  have len : d.length = n + 3 := rfl
  have z0 := step_zero 0 (count d (n+2)) 3 (tail := s) (by
    intro c hc he
    have := step_small he
    exact a (by rwa [← show c = 0 by omega]))
  have z1 := step_zero 1 (count d (n+1)) 3 (tail := s) (by
    intro c hc he
    have := step_small he
    have k : c = 0 ∨ c = 1 := by omega
    grind)
  have no2 : 2 ∈ s → step 2 (count d (n+1)) 3 s ≠ 0 := by
    intro k
    exact Nat.ne_of_gt (tail_positive t 2 (by decide) k _ (by
      change n+1+pop 2 d.length+1 ≤ d.length
      have u := pop_two d.length
      omega))
  have ok3 : 3 ∈ s → 0 < step 3 (count d n) 3 s := by
    intro k
    exact tail_positive t 3 (by decide) k _ (by
      change n+pop 3 d.length+1 ≤ d.length
      have u := pop_three d.length
      omega)
  have ok5 : 5 ∈ s → 0 < step 5 (count d n) 3 s := by
    intro k
    exact tail_positive t 5 (by decide) k _ (by
      change n+pop 5 d.length+1 ≤ d.length
      have u := pop_five d.length
      omega)
  have u : count d (n+3) 0 = count d (n+2) 1 + count d (n+2) 2 := by
    rw [count]
    exact (mass0 s _).trans (by rw [z0,Nat.add_zero])
  have v : count d (n+2) 1 = count d (n+1) 3 + count d (n+1) 5 := by
    rw [count]
    exact (mass1 s _).trans (by rw [z1,Nat.add_zero]) 
  have f : count d (n+2) 2 = count d (n+1) 3 + step 2 (count d (n+1)) 3 s :=
    mass2 s _
  have z2 : 2 ∉ s := by
    intro w
    have y : 3 * count d (n+2) 2 ≤ count d (n+3) 0 := left_minor q
    have z : 3 * count d (n+1) 5 ≤ count d (n+3) 0 := right_minor q
    have g := no2 w
    omega
  refine ⟨{
    n := count d (n+3) 0
    a := count d (n+2) 2
    b := count d (n+1) 3
    c := count d (n+1) 5
    e := step 2 (count d (n+1)) 3 s
    k := count d n 7
    i := step 3 (count d n) 3 s
    j := step 5 (count d n) 3 s
    all_words := by omega
    first_swap := by omega
    minority12 := left_minor q
    minority23 := right_minor q
    left := ?_
    right := ?_
    second := no2
    after12 := ?_
    after13 := ?_
    joined := ?_
  }⟩
  · exact (mass3 s _).symm
  · exact (mass5 s _).symm
  · intro nonzero
    apply Classical.byContradiction
    intro no
    apply nonzero
    apply step_zero
    intro c hc he
    have := step_small he
    have k : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    grind
  · intro nonzero
    apply Classical.byContradiction
    intro no
    apply nonzero
    apply step_zero
    intro c hc he
    have := step_small he
    have v := no_four_six t hc
    have k : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 5 := by omega
    have m : c ≠ 2 := fun w => by rw [w] at he; contradiction
    have o : c ≠ 3 := fun w => by rw [w] at he; contradiction
    grind
  · rcases extra_code t h a b z2 with v|v
    · have := ok3 v
      omega
    · have := ok5 v
      omega
theorem start_counts {d : List Nat} (t : Topological d)
    (h : NoCut d) (q : Minority d) : CountInput d := by
  intro tail e a b
  subst d
  exact starts_data t h q a b
end Cover
end

section
namespace Insert
open Cover
open Tercio
variable {K S I : Type} {d o : Word} {n : Nat} {A : Table K S}
def distinct : List Word → List Word
  | [] => []
  | w::ws => let t := distinct ws; if w ∈ t then t else w::t
theorem mem_distinct {w : Word} {l : List Word} : w ∈ distinct l ↔ w ∈ l := by
  induction l generalizing w with
  | nil => simp [distinct]
  | cons u l ih =>
    rw [distinct]
    split
    · next a =>
        have e := ih.mp a
        simp [ih]
        grind
    simp [ih]
theorem nd_distinct (l : List Word) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons u l ih =>
    rw [distinct]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩
def outers (d : Word) (n : Nat) := distinct ((orders d).map (outside n))
theorem mem_outers : o ∈ outers d n ↔ Exterior d n o := by
  rw [outers,mem_distinct,List.mem_map]
  rfl
theorem orders_nonempty (t : Topological d) : orders d ≠ [] := by
  have a : 0 < (orders d).length := by
    rw [length_orders]
    exact count_pos t (by rw [pop_zero];omega)
  exact List.length_pos_iff.mp a
theorem outers_nonempty (t : Topological d) (n : Nat) : outers d n ≠ [] := by
  obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil _ (orders_nonempty t)
  exact List.ne_nil_of_mem (mem_outers.mpr ⟨w,m,rfl⟩ : outside n w ∈ outers d n)
theorem partitioned (d : Word) (n : Nat) :
    (orders d).Perm ((outers d n).flatMap (Fibre d n)) := by
  refine same (nodup_orders d) ?_ ?_
  · apply flat_unique (nd_distinct _) (fun o _ => nd_fibre d n o)
    intro x _ y _ w a b
    exact (mem_fibre.mp a).2.symm.trans (mem_fibre.mp b).2
  · intro w
    rw [List.mem_flatMap]
    exact ⟨fun a => ⟨_,mem_outers.mpr ⟨w,a,rfl⟩,mem_fibre.mpr ⟨a,rfl⟩⟩,
      by rintro ⟨_,_,m⟩;exact (mem_fibre.mp m).1⟩
namespace Model
variable (B : Model d n A)
theorem grouped (F : Tariff) (a : B.Agrees F) (keys : Word → List K)
    (e : ∀ o ∈ outers d n, B.Encoded o (keys o)) :
    ((orders d).map (F.bill n)).Perm ((outers d n).flatMap (fun o =>
      (B.asBlocks F a).histories (keys o) (B.beginScores F))) := by
  have start := (partitioned d n).map (F.bill n)
  rw [List.map_flatMap] at start
  apply start.trans
  suffices w : ∀ l : List Word, l ⊆ outers d n →
      (l.flatMap (fun o => (Fibre d n o).map (F.bill n))).Perm
      (l.flatMap (fun o => (B.asBlocks F a).histories (keys o) (B.beginScores F))) from
    w _ (List.Subset.refl _)
  intro l
  induction l with
  | nil => intro;exact .nil
  | cons x l ih =>
    intro h
    have m : x ∈ outers d n := h (by simp)
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (B.fibre_histories F a (mem_outers.mp m) (e x m)).append
      (ih (fun {u} v => h (by simp [v])))
theorem one_each (F : Tariff) (a : B.Agrees F)
    (h : ∀ o, Exterior d n o → ∃ ks, B.Encoded o ks ∧
      0 < A.run ks (collect (B.beginScores F))) :
    ((outers d n).length : Int) ≤ total (orders d) (F.bill n) := by
  rw [← mass_map,mass_perm ((partitioned d n).map (F.bill n)),List.map_flatMap,mass_flat]
  apply total_ge
  intro o m
  have e := mem_outers.mp m
  obtain ⟨ks,f,v⟩ := h o e
  rw [mass_map,B.fibre_sum F a e f]
  omega
theorem contradiction (F : Tariff) (a : B.Agrees F)
    (h : ∀ o, Exterior d n o → ∃ ks, B.Encoded o ks ∧
      0 < A.run ks (collect (B.beginScores F)))
    (r : List I) (f : I → Word → Int) (weights : I → Int)
    (hw : ∀ i ∈ r, 0 ≤ weights i) (hi : ∀ i ∈ r, total (orders d) (f i) ≤ 0)
    (rounding : ∀ x ∈ orders d, F.bill n x ≤ total r (fun i => weights i * f i x)) :
    False := by
  have lo := B.one_each F a h
  have up := weighted_upper _ _ _ _ _ hw hi rounding
  have pos := List.length_pos_iff.mpr (outers_nonempty B.ord n)
  omega
end Model
end Insert
end

section
namespace Insert
open Cover
variable {d o : Word} {n p r : Nat} {ban : List Nat}
theorem bounded_bits (m : Nat) (h : ∀ i, m.testBit i = true → i < n) :
    m < 2 ^ n := by
  have eq : m % 2 ^ n = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    cases a : m.testBit i with
    | false => simp
    | true => simp [h i a]
  rw [← eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem exists_required (d : Word) (n : Nat) (o : Word) :
    ∃ r, Requirement d n o r := by
  classical
  let L := (List.range n).filter (fun i =>
    decide (∃ x ∈ o, ∃ h : x < d.length, d[x].testBit i = true))
  refine ⟨carry 0 L,?_⟩
  intro i
  simp [bit_carry,L]
theorem Requirement.legal (a : Requirement d n o r) (t : Topological d) (l : n ≤ d.length) :
    Legal (d.take n) r := by
  refine ⟨?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left l]
    exact bounded_bits r (fun i hi => ((a i).mp hi).1)
  · intro i hi bi j bj
    obtain ⟨u,x,m,hx,bx⟩ := (a i).mp bi
    have li := Nat.lt_of_lt_of_le u l
    rw [List.getElem_take] at bj
    have ji := earlier_bit t li bj
    exact ⟨ji,(a j).mpr ⟨Nat.lt_trans ji u,x,m,hx,t.transitive i li x hx bx j bj⟩⟩
theorem Requirement.mono {o' : Word} (a : Requirement d n o p)
    (b : Requirement d n o' r) (s : o ⊆ o') : InMask p r := by
  intro i e
  obtain ⟨u,x,m,h,t⟩ := (a i).mp e
  exact (b i).mpr ⟨u,x,s m,h,t⟩
theorem first_legal (t : Topological d) (l : n ≤ d.length)
    {x : Nat} (a : Next d n [] x) :
    ∃ h : x < d.length, Legal (d.take n) d[x] := by
  obtain ⟨_,_,h,req⟩ := a
  have small : ∀ i, d[x].testBit i = true → i < n := by
    intro i b
    exact Nat.lt_of_not_ge (fun e => by have := req i e b; contradiction)
  refine ⟨h,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left l]
    exact bounded_bits _ small
  · intro i hi bi j bj
    rw [List.getElem_take] at bj
    have u := Nat.lt_of_lt_of_le (small i bi) l
    exact ⟨earlier_bit t u bj,t.transitive i u x h bi _ bj⟩
theorem first_has (h : Has d n o) (z : o ≠ []) : ∃ x ∈ o, Next d n [] x := by
  induction o using rev_ind with
  | z => contradiction
  | s u x ih =>
    obtain ⟨b,a⟩ := prev_has h
    by_cases w : u = []
    · subst u
      exact ⟨x,by simp,a⟩
    obtain ⟨y,m,f⟩ := ih b w
    exact ⟨y,by simp [m],f⟩
def Allows (d : Word) (n : Nat) (ban : List Nat) (r : Nat) : Prop :=
  ∃ p, Legal (d.take n) p ∧ p ∉ ban ∧ InMask p r
theorem requirement_allows (t : Topological d) (l : n ≤ d.length)
    (b : Absent ban (d.drop n)) (h : Has d n o) (z : o ≠ [])
    (a : Requirement d n o r) : Allows d n ban r := by
  obtain ⟨x,m,f⟩ := first_has h z
  obtain ⟨hx,v⟩ := first_legal t l f
  refine ⟨d[x],v,?_,?_⟩
  · intro g
    apply b _ g
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le f.1
    exact List.mem_iff_getElem.mpr ⟨k,by rw [List.length_drop]; omega,List.getElem_drop⟩
  · intro i bi
    have small : i < n := by
      by_cases u : i < n
      · exact u
      have e := Nat.lt_of_lt_of_le v.1
        (Nat.pow_le_pow_right (by decide)
          (by rw [List.length_take,Nat.min_eq_left l]; omega : (d.take n).length ≤ i))
      rw [Nat.testBit_lt_two_pow e] at bi
      contradiction
    exact (a i).mpr ⟨small,x,m,hx,bi⟩
end Insert
end

section
namespace Insert
open Tercio
variable {K S : Type} {A : Table K S}
theorem mem_expand_iff {k : K} {ks : List K} {z : K → Nat} :
    k ∈ expand z ks ↔ k ∈ ks ∧ z k ≠ 0 := by
  induction ks with
  | nil => simp [expand]
  | cons u us ih =>
    rw [expand,List.mem_append,List.mem_replicate,ih,List.mem_cons]
    grind
theorem expand_none {ks : List K} {z : K → Nat} (h : ∀ i ∈ ks, z i = 0) :
    expand z ks = [] := by
  exact List.eq_nil_iff_forall_not_mem.mpr (fun x m =>
    (mem_expand_iff.mp m).2 (h x (mem_expand_iff.mp m).1))
def bump [DecidableEq K] (k : K) (z : K → Nat) (i : K) : Nat :=
  if i = k then z i + 1 else z i
theorem expand_bump [DecidableEq K] {le : K → K → Prop} (refl : ∀ k, le k k)
    {ts : List K} {k : K} {z : K → Nat}
    (ordered : ts.Pairwise (fun i j => ¬le j i)) (m : k ∈ ts)
    (last : ∀ u ∈ expand z ts, le u k) :
    expand (bump k z) ts = expand z ts ++ [k] := by
  induction ts with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨b,t⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp m with rfl|e
    · have off (u : K) (hu : u ∈ is) : z u = 0 := by
        by_cases f : z u = 0
        · exact f
        exact False.elim (b u hu (last u (mem_expand_iff.mpr ⟨by simp [hu],f⟩)))
      have sameTail (u : K) (hu : u ∈ is) : bump k z u = 0 := by
        have ne : u ≠ k := fun e => b u hu (e ▸ refl u)
        simp [bump,off u hu,ne]
      rw [expand,expand,expand_none sameTail,expand_none off]
      simp only [List.append_nil,bump,ite_true,List.replicate_succ']
    · have neq : i ≠ k := fun f => b k e (f ▸ refl i)
      have v : ∀ u ∈ expand z is, le u k := by
        intro u a
        apply last
        rw [expand]
        exact List.mem_append.mpr (.inr a)
      rw [expand,expand,ih t e v, List.append_assoc]
      simp [bump,neq]
theorem snoc_ind {P : List K → Prop} (d : List K) (nil : P [])
    (one : ∀ a x, P a → P (a ++ [x])) : P d := by
  rw [← List.reverse_reverse d]
  generalize d.reverse = r
  induction r with
  | nil => exact nil
  | cons x r ih => rw [List.reverse_cons];exact one _ _ ih
theorem sorted_expand [DecidableEq K] {le : K → K → Prop} (refl : ∀ k, le k k)
    {ts ks : List K} (ordered : ts.Pairwise (fun i j => ¬le j i))
    (pool : ks ⊆ ts) (asc : ks.Pairwise le) : ∃ z, expand z ts = ks := by
  induction ks using snoc_ind with
  | nil => exact ⟨fun _ => 0,expand_none (by simp)⟩
  | one l k ih =>
    obtain ⟨u,_,t⟩ := List.pairwise_append.mp asc
    obtain ⟨z,e⟩ := ih (fun {i} m => pool (by simp [m])) u
    have last (i : K) (h : i ∈ expand z ts) : le i k :=
      t i (e ▸ h) k (by simp)
    exact ⟨bump k z,(expand_bump refl ordered (pool (by simp)) last).trans (by rw [e])⟩
theorem expand_chain {M : Table.Masks A} {ts : List K} {z : K → Nat}
    (p : (expand z ts).Pairwise (fun i j => M.ok i j = true)) : M.Chain ts z := by
  induction ts with
  | nil => exact .nil
  | cons i is ih =>
    rw [expand] at p
    obtain ⟨_,u,f⟩ := List.pairwise_append.mp p
    exact List.pairwise_cons.mpr ⟨fun j a x y =>
      f i (List.mem_replicate.mpr ⟨x,rfl⟩) j (mem_expand_iff.mpr ⟨a,y⟩),ih u⟩
end Insert
end

section
namespace Insert
open Cover
open Tercio
variable {K S : Type} {d o : Word} {n : Nat} {A : Table K S}
variable {M : Table.Masks A} {ban : List Nat} {types ks : List K}
theorem InMask.refl (p : Nat) : InMask p p := fun _ h => h
theorem InMask.antisymm {p q : Nat} (a : InMask p q) (b : InMask q p) : p = q := by
  apply Nat.eq_of_testBit_eq
  exact fun i => Bool.eq_iff_iff.mpr ⟨a i,b i⟩
namespace Model
variable (B : Model d n A)
structure Catalogue (ban : List Nat) (M : Table.Masks A) (types : List K) : Prop where
  bounded : ∀ j, InMask (B.state j) (B.state A.top)
  terminal : ∃ k, B.req k = B.state A.top
  covers : ∀ p, Legal (d.take n) p → Allows d n ban p → p ≠ B.state A.top →
    ∃ k ∈ types, B.req k = p
  order : types.Pairwise (fun i j => ¬InMask (B.req j) (B.req i))
  compatible : ∀ i ∈ types, ∀ j ∈ types, InMask (B.req i) (B.req j) → M.ok i j = true
theorem contained (b : B.Encoded o ks) {o' : Word} (h : o ⊆ o')
    {r : Nat} (a : Requirement d n o' r) :
    ∀ k ∈ ks, InMask (B.req k) r := by
  induction b with
  | start => simp
  | @next o x k ks _ e ih =>
    intro i hi
    rcases List.mem_append.mp hi with m|m
    · exact ih (fun {j} f => h (by simp [f])) i m
    · have q : i = k := by simpa using m
      subst i
      exact e.mono a h
theorem growing (b : B.Encoded o ks) :
    ks.Pairwise (fun i j => InMask (B.req i) (B.req j)) := by
  induction b with
  | start => exact .nil
  | @next o x k ks prev e ih =>
    refine List.pairwise_append.mpr ⟨ih,List.pairwise_singleton _ _,?_⟩
    intro i hi j hj
    have q : j = k := by simpa using hj
    subst j
    exact B.contained prev (fun {y} f => by simp [f]) e i hi
theorem tracked (C : B.Catalogue ban M types) (v : Absent ban (d.drop n)) (a : Has d n o) :
    ∃ ps tail, B.Encoded o (ps ++ tail) ∧ ps ⊆ types ∧
      ∀ k ∈ tail, B.req k = B.state A.top := by
  induction o using rev_ind with
  | z => exact ⟨[],[],.start,by simp,by simp⟩
  | s u x ih =>
    obtain ⟨p,_⟩ := prev_has a
    obtain ⟨ps,tail,f,m,b⟩ := ih p
    obtain ⟨r,g⟩ := exists_required d n (u ++ [x])
    by_cases full : r = B.state A.top
    · obtain ⟨k,hk⟩ := C.terminal
      have l : Requirement d n (u ++ [x]) (B.req k) := by rw [hk,← full];exact g
      refine ⟨ps,tail ++ [k],?_,m,?_⟩
      · rw [← List.append_assoc]
        exact .next f l
      · intro i hi
        rcases List.mem_append.mp hi with t|t
        · exact b _ t
        · rw [show i = k by simpa using t]; exact hk
    · have z : tail = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i mi
        have rel := B.contained f (fun {j} p => by simp [p]) g i (by simp [mi])
        rw [b i mi] at rel
        exact full (InMask.antisymm (fun j hj => (B.top j).mpr ((g j).mp hj).1) rel)
      subst tail
      rw [List.append_nil] at f
      have ex := requirement_allows B.ord B.le v a (by simp) g
      obtain ⟨k,mk,eq⟩ := C.covers _ (g.legal B.ord B.le) ex full
      refine ⟨ps ++ [k],[],?_,?_,by simp⟩
      · rw [List.append_nil]
        exact .next f (by rw [eq];exact g)
      · intro i hi
        rcases List.mem_append.mp hi with t|t
        · exact m t
        · rw [show i = k by simpa using t];exact mk
theorem to_chain [DecidableEq K] (C : B.Catalogue ban M types)
    (v : Absent ban (d.drop n)) (a : Has d n o) :
    ∃ z tail, B.Encoded o (expand z types ++ tail) ∧ M.Chain types z ∧
      ∀ k ∈ tail, ∀ j, A.active k j = true → j = A.top := by
  obtain ⟨ps,tail,q,s,u⟩ := B.tracked C v a
  have asc := (List.pairwise_append.mp (B.growing q)).1
  obtain ⟨z,e⟩ := sorted_expand (le:=fun i j => InMask (B.req i) (B.req j)) (fun _ => InMask.refl _) C.order s asc
  refine ⟨z,tail,by rw [e];exact q,?_,?_⟩
  · apply expand_chain
    rw [e]
    suffices h : ∀ l : List K, l ⊆ types →
        l.Pairwise (fun i j => InMask (B.req i) (B.req j)) →
        l.Pairwise (fun i j => M.ok i j = true) from h ps s asc
    intro l
    induction l with
    | nil => intros; exact .nil
    | cons i l ih =>
      intro p b
      obtain ⟨rel,dn⟩ := List.pairwise_cons.mp b
      have m : i ∈ types := p (by simp)
      have t : l ⊆ types := fun {y} a => p (by simp [a])
      exact List.pairwise_cons.mpr ⟨fun j hj => C.compatible _ m _ (t hj) (rel _ hj), ih t dn⟩
  · intro k hk j f
    have r := (B.enabled k j).mp f
    rw [u k hk] at r
    exact B.unique _ _ (InMask.antisymm (C.bounded j) r)
end Model
end Insert
end

section
namespace Tercio.Table
variable {K S : Type}
structure Engine (K S : Type) where
  top : S
  next : K → List K
  skip : K → Vec S → Bool
  diff : K → Vec S → Vec S
  full : K → Vec S → Vec S → Vec S
namespace Engine
variable (G : Engine K S)
def check : Nat → Int → List K → Vec S → Bool
  | 0, _, _, _ => false
  | t+1, c, allowed, x =>
    decide (c ≤ x.v G.top) &&
    allowed.all (fun k =>
      G.skip k x ||
      (let y := G.diff k x
       let options := G.next k
       check t 0 options y || check t c options (G.full k x y)))
variable {A : Table K S}
structure Correct (D : Potential A) (rel : K → K → Prop) : Prop where
  final : G.top = A.top
  ordered : ∀ k j, rel k j → A.Later k j
  next_key : ∀ k j, rel k j → j ∈ G.next k
  pruning : ∀ k x, G.skip k x = true → ∀ j, A.active k j = true → j ≠ A.top →
    0 ≤ x.v j + D.L j * x.u j
  difference : ∀ k x, G.diff k x = A.N k x
  step : ∀ k x, G.full k x (G.diff k x) = A.T k x
variable {G} {D : Potential A} {rel : K → K → Prop}
theorem correct {t c ks x} (ok : G.Correct D rel) (e : A.Terminal)
    (test : G.check t c ks x = true) (u : ∀ j, 0 ≤ x.u j)
    (w : List K) (m : w ⊆ ks) (s : w.Pairwise rel) : c ≤ A.run w x := by
  induction t generalizing c ks x w with
  | zero => simp [check] at test
  | succ t ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at test
    induction w with
    | nil => simpa only [run, ok.final] using test.1
    | cons k w shorter =>
      obtain ⟨step, tail⟩ := List.pairwise_cons.mp s
      have sub : w ⊆ G.next k := fun {_} h => ok.next_key _ _ (step _ h)
      have prefix_bound : c ≤ A.run w x :=
        shorter (fun {_} h => m (by simp [h])) tail
      have lift (h : 0 ≤ A.run w (A.N k x)) : c ≤ A.run (k::w) x := by
        rw [A.run_cons k w x (fun j b => ok.ordered k j (step j b))]
        omega
      have got := test.2 k (m (by simp))
      simp only [Bool.or_eq_true] at got
      rcases got with prune|delta|actual
      · exact lift (D.safe_run (D.safe_skip e u (ok.pruning _ _ prune)) w)
      · rw [ok.difference] at delta
        exact lift (ih delta (D.counts u) w sub tail)
      · rw [ok.step] at actual
        have pos : ∀ j, 0 ≤ (A.T k x).u j := by
          intro j
          have a : 0 ≤ (A.E k x).u j := by
            simp only [E]; split
            · exact u j
            · exact Int.le_refl _
          exact Int.add_nonneg a (D.counts u j)
        exact ih actual pos w sub tail
end Engine
end Tercio.Table
end

section
namespace Tercio
variable {m : Nat} {α : Type}
structure Bank (m : Nat) (α : Type) where
  data : Vector α m
def Bank.get (a : Bank m α) (i : Fin m) : α := a.data[i.val]
def cache (f : Fin m → α) : Bank m α := ⟨Vector.ofFn f⟩
@[simp] theorem cache_eq (f : Fin m → α) : (cache f).get = f := by
  funext i
  simp [cache,Bank.get]
def splitVec (p : Fin m → Int × Int) : Vec (Fin m) :=
  ⟨fun i => (p i).1,fun i => (p i).2⟩
def freeze (f : Fin m → Int × Int) : Vec (Fin m) :=
  splitVec (cache f).get
namespace Table
abbrev System (m : Nat) := Table (Fin m) (Fin m)
variable (A : System m)
def used (k : Fin m) : List (Fin m) := A.states.filter (A.active k)
def remain (k : Fin m) : List (Fin m) := (A.used k).filter (· != A.top)
def column (x : Vec (Fin m)) (h : Fin m) :
    List (Fin m) → Int × Int
  | [] => (0,0)
  | j::js =>
    let s := column x h js
    if A.up j h then
      let a := A.e j h
      let u := x.u j
      (s.1 + a*u,s.2 + a*(x.v j + A.rate j*u) + A.cost j h*u)
    else s
theorem col_ok (k : Fin m) (x : Vec (Fin m)) (h : Fin m) (l : List (Fin m)) :
    A.column x h (l.filter (A.active k)) =
    (total l (A.count k x h),total l (A.score k x h)) := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    cases a : A.active k j <;> cases b : A.up j h <;>
      simp only [List.filter_cons, a, b, Bool.false_eq_true, ite_false, ite_true,
        column, ih, total, count, score, Bool.and_self, Bool.and_true, Bool.and_false,
        Int.zero_add]
    all_goals grind
def fastN (src : Fin m → List (Fin m)) (k : Fin m) (x : Vec (Fin m)) : Vec (Fin m) :=
  let js := src k
  freeze (fun h =>
    if A.active k h then
      let y := A.column x h js
      (y.1,A.rate h*x.u h+y.2)
    else (0,0))
def fastT (k : Fin m) (x y : Vec (Fin m)) : Vec (Fin m) :=
  freeze (fun i =>
    if A.active k i then (x.u i + y.u i,x.v i + y.v i) else (y.u i,y.v i))
structure Increasing (A : System m) : Prop where
  has : ∀ j, j ∈ A.states
  mono : ∀ i j k, A.active i j = true → A.active j k = true → A.active i k = true
  move : ∀ j k, A.up j k = true → A.active j k = true
variable {A}
theorem Increasing.cold (a : Increasing A) {k h : Fin m}
    (b : A.active k h = false) (x : Vec (Fin m)) :
    (A.N k x).u h = 0 ∧ (A.N k x).v h = 0 := by
  have z (j : Fin m) : (A.active k j && A.up j h) = false := by
    cases t : A.active k j with
    | false => rfl
    | true =>
      cases u : A.up j h with
      | false => rfl
      | true =>
        have r := a.mono _ _ _ t (a.move j h u)
        rw [b] at r
        contradiction
  refine ⟨total_zero _ (fun j => by simp [count,z]),?_⟩
  have t : total A.states (A.score k x h) = 0 :=
    total_zero _ (fun j => by simp [score,z])
  simp [N,diag,b,t]
theorem Increasing.fast (a : Increasing A) (k : Fin m) (x : Vec (Fin m)) :
    A.fastN A.used k x = A.N k x := by
  apply Vec.ext <;> funext h
  all_goals
    cases b : A.active k h with
    | false => simp [fastN,freeze,splitVec,b,(a.cold b x).1,(a.cold b x).2]
    | true => simp [fastN,freeze,splitVec,b,used,A.col_ok,N,diag]
theorem fastT_eq (k : Fin m) (x y : Vec (Fin m)) :
    A.fastT k x y = (A.E k x).add y := by
  apply Vec.ext <;> funext h <;> cases b : A.active k h <;> simp [fastT,freeze,splitVec,b,E,Vec.add]
variable (A)
def machine (L : Fin m → Int) (next src : Fin m → List (Fin m)) :
    Engine (Fin m) (Fin m) :=
  ⟨A.top,next,
    fun k x => (next k).all (fun j => decide (0 ≤ x.v j + L j*x.u j)),
    A.fastN src,A.fastT⟩
def engine (L : Fin m → Int) : Engine (Fin m) (Fin m) :=
  A.machine L (cache A.remain).get (cache A.used).get
def increasing (k j : Fin m) : Prop := A.active k j = true ∧ j ≠ A.top
variable {A}
theorem Increasing.correct (a : Increasing A) (D : Potential A) :
    (A.engine D.L).Correct D A.increasing := by
  simp only [engine,cache_eq,machine]
  refine ⟨rfl,?_,?_,?_,a.fast,?_⟩
  · intro k j p h b
    exact a.mono _ _ _ p.1 b
  · intro k j p
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨a.has j,p.1⟩,bne_iff_ne.mpr p.2⟩
  · intro k x good j hj ne
    exact of_decide_eq_true (List.all_eq_true.mp good j
      (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨a.has j,hj⟩,bne_iff_ne.mpr ne⟩))
  · intro k x
    change A.fastT k x (A.fastN A.used k x) = A.T k x
    rw [a.fast,fastT_eq];rfl
end Table
end Tercio
end

section
namespace Insert.Census
open Cover Tercio
abbrev Fee := Nat → Word → Int
abbrev Pair := Int × Int
def listing (d : Word) (fee : Fee) (p : Nat) : List (Nat × Int) :=
  ((pieces d d.length p).filter (fun w => w.all (fun i => decide (i < d.length)))).map
    (fun w => (carry p w,fee p w))
def sumAt (q : Nat) : List (Nat × Int) → Pair
  | [] => (0,0)
  | (r,v)::s =>
    let t := sumAt q s
    if r = q then (t.1+1,t.2+v) else t
private theorem gather (p q n : Nat) (fee : Fee) (s : List Word) :
    sumAt q ((s.filter (fun w => w.all (fun i => decide (i < n)))).map
               (fun w => (carry p w,fee p w))) =
    let l := (s.filter (fun w => w.all (fun i => decide (i < n)) &&
                                         decide (carry p w = q))).map (fee p)
    (size l,mass l) := by
  induction s with
  | nil => simp [sumAt]
  | cons w s ih =>
    cases a : w.all (fun i => decide (i < n)) <;>
      by_cases h : carry p w = q <;>
      simp only [List.filter_cons, a, h, Bool.false_eq_true, ite_false, ite_true,
        List.map_cons, sumAt, ih, Bool.false_and, Bool.true_and, decide_true, decide_false,
        size_cons, mass_cons] <;> grind
theorem listing_correct {d e : Word} {n : Nat} (h : e.take n = d) (l : n = d.length)
    (fee : Fee) (p q : Nat) :
    sumAt q (listing d fee p) =
    (size ((blocks e n p q).map (fee p)),mass ((blocks e n p q).map (fee p))) := by
  unfold blocks
  rw [h,l]
  exact gather p q d.length fee _
abbrev State (m : Nat) := Fin (m+1)
structure Plan (m : Nat) where
  codes : Word
  ban : List Nat
  fee : Tariff
  mask : State m → Nat
namespace Plan
variable {m : Nat} (P : Plan m)
def edges : Bank (m+1) (Bank (m+1) Pair) :=
  cache (fun i =>
    let xs := listing P.codes (P.fee.fees P.codes.length) (P.mask i)
    cache (fun j => sumAt (P.mask j) xs))
def begin : Vec (State m) :=
  let xs := listing P.codes (fun _ => P.fee.bill P.codes.length) 0
  freeze (fun j => sumAt (P.mask j) xs)
theorem edges_exact {d : Word} {n : Nat} (h : d.take n = P.codes)
    (l : n = P.codes.length) (j r : State m) :
    (P.edges.get j).get r =
      let s := (blocks d n (P.mask j) (P.mask r)).map (P.fee.fees n (P.mask j))
      (size s,mass s) := by
  simp only [edges,cache_eq]
  subst n
  exact listing_correct h rfl (P.fee.fees _) _ _
theorem begin_exact {d : Word} {n : Nat} (h : d.take n = P.codes)
    (l : n = P.codes.length) :
    P.begin = collect (fun j => (blocks d n 0 (P.mask j)).map (P.fee.bill n)) := by
  subst n
  have a (j : State m) := listing_correct h rfl (fun _ => P.fee.bill P.codes.length) 0 (P.mask j)
  apply Vec.ext <;> funext j <;> simp only [begin,freeze,splitVec,cache_eq,a,collect]
end Plan
end Insert.Census
end

section
namespace Insert.Census
open Cover Tercio
def sub (p q : Nat) : Bool := p &&& q == p
@[simp] theorem sub_true (p q : Nat) : sub p q = true ↔ InMask p q := by
  simp only [sub,beq_iff_eq,Cover.included,InMask]
namespace Plan
variable {m : Nat} (P : Plan m)
def masks : Bank (m+1) (Bank (m+1) Bool) :=
  cache (fun i => cache (fun j => sub (P.mask i) (P.mask j)))
def assemble (M : State m → Bank (m+1) Bool) (V : State m → Bank (m+1) Pair) :
    Table.System (m+1) :=
  { states := List.finRange (m+1)
    top := Fin.last m
    n := m+1
    rank := fun j => j.val+1
    active := fun k j => j == Fin.last m || (M k).get j
    up := fun i j => decide (i < j) && (M i).get j
    e := fun i j => ((V i).get j).1
    cost := fun i j => ((V i).get j).2
    rate := (cache (fun j => P.fee.rate (P.mask j))).get
    top_active := by intros;simp
    height := by intros;omega
    rise := by intro i j h;simp only [Bool.and_eq_true,decide_eq_true_eq] at h;exact Nat.succ_lt_succ h.1
    gate := by intros;omega }
def table : Table.System (m+1) :=
  P.assemble P.masks.get P.edges.get
def keys : List (State m) := (List.finRange (m+1)).filter (· != Fin.last m)
def shape : Bool :=
  let s := List.finRange (m+1)
  (P.mask (Fin.last m) == 2 ^ P.codes.length - 1) &&
  s.all (fun i => sub (P.mask i) (P.mask (Fin.last m)) &&
    s.all (fun j => !sub (P.mask i) (P.mask j) || decide (i ≤ j))) &&
  (ideals P.codes).all (fun p =>
    (P.ban.contains p && !(s.any (fun i => sub (P.mask i) p))) ||
    s.any (fun i => P.mask i == p))
structure Valid (P : Plan m) : Prop where
  last : P.mask (Fin.last m) = 2 ^ P.codes.length - 1
  bounded : ∀ i, InMask (P.mask i) (P.mask (Fin.last m))
  mono : ∀ i j, InMask (P.mask i) (P.mask j) → i ≤ j
  present : ∀ p ∈ ideals P.codes, (p ∉ P.ban ∨ ∃ i, InMask (P.mask i) p) →
    ∃ i, P.mask i = p
theorem shape_ok (a : P.shape = true) : P.Valid := by
  simp only [shape,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_finRange,true_implies,true_and,sub_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true',List.contains_iff_mem] at a
  refine ⟨a.1.1,fun i => (a.1.2 i).1,?_,?_⟩
  · intro i j b
    exact ((a.1.2 i).2 j).resolve_left (by rw [(sub_true _ _).mpr b];simp)
  · intro p h b
    apply (a.2 p h).resolve_left
    rintro ⟨z,t⟩
    rcases b with miss|⟨i,w⟩
    · exact miss z
    · have r : (List.finRange (m+1)).any (fun i => sub (P.mask i) p) = true :=
        List.any_eq_true.mpr ⟨i,List.mem_finRange _,(sub_true _ _).mpr w⟩
      simp [r] at t
variable {P}
namespace Valid
variable (a : P.Valid)
include a
theorem unique (i j : State m) (e : P.mask i = P.mask j) : i = j := by
  apply Fin.le_antisymm
  · exact a.mono _ _ (by rw [e];exact InMask.refl _)
  · exact a.mono _ _ (by rw [e];exact InMask.refl _)
theorem enabled (k j : State m) : P.table.active k j = true ↔ InMask (P.mask k) (P.mask j) := by
  simp only [table,assemble,masks,cache_eq,Bool.or_eq_true,beq_iff_eq,sub_true]
  exact ⟨fun h => h.elim (fun e => by rw [e];exact a.bounded k) id,Or.inr⟩
theorem strict (j h : State m) :
    P.table.up j h = true ↔ j ≠ h ∧ InMask (P.mask j) (P.mask h) := by
  simp only [table,assemble,masks,cache_eq,Bool.and_eq_true,decide_eq_true_eq,sub_true]
  exact ⟨fun b => ⟨Fin.ne_of_lt b.1,b.2⟩,fun b => ⟨Nat.lt_of_le_of_ne (show j.val ≤ h.val from a.mono _ _ b.2)
    (fun e => b.1 (Fin.ext e)),b.2⟩⟩
theorem increasing : P.table.Increasing := by
  refine ⟨List.mem_finRange,?_,?_⟩
  · intro i j k h e
    exact (a.enabled _ _).mpr (fun r b => (a.enabled _ _).mp e r ((a.enabled _ _).mp h r b))
  · intro i j b
    exact (a.enabled _ _).mpr ((a.strict _ _).mp b).2
def guard (a : P.Valid) : Table.Masks P.table :=
  ⟨P.table.active,fun i j t k b => a.increasing.mono i j k t b⟩
variable {d : Word} {n : Nat}
def model (a : P.Valid) (t : Topological d) (r : n ≤ d.length)
    (h : d.take n = P.codes) : Model d n P.table where
  ord := t
  le := r
  state := P.mask
  req := P.mask
  unique := a.unique
  complete := by
    intro p legal k
    exact a.present _ (by rw [← h];exact legal_mem legal) (.inr k)
  nodup := List.nodup_finRange _
  all := List.mem_finRange
  top := by
    intro i
    change (P.mask (Fin.last m)).testBit i = true ↔ i < n
    rw [a.last,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,← h,List.length_take,Nat.min_eq_left r]
  enabled := a.enabled
  move := a.strict
theorem stocks (t : Topological d) (r : n ≤ d.length) (h : d.take n = P.codes) :
    (a.model t r h).Catalogue P.ban a.guard (keys (m:=m)) := by
  refine ⟨a.bounded,⟨Fin.last m,rfl⟩,?_,?_,?_⟩
  · intro p lega al ne
    obtain ⟨q,g,z,l⟩ := al
    obtain ⟨k,b⟩ := a.present _ (by rw [← h];exact legal_mem g) (.inl z)
    obtain ⟨j,u⟩ := a.present _ (by rw [← h];exact legal_mem lega)
      (.inr ⟨k,by rw [b];exact l⟩)
    refine ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr ?_⟩,u⟩
    rintro rfl
    exact ne u.symm
  · apply (List.Pairwise.filter _ (List.pairwise_lt_finRange (m+1))).imp
    intro i j e z
    exact Nat.not_le_of_lt (show i.val < j.val from e) (a.mono j i z)
  · intro i _ j _ e
    exact (a.enabled _ _).mpr e
theorem agrees (t : Topological d) (r : n ≤ d.length) (h : d.take n = P.codes) :
    (a.model t r h).Agrees P.fee := by
  have u : n = P.codes.length := by rw [← h,List.length_take,Nat.min_eq_left r]
  refine ⟨?_,?_,?_⟩
  · intro j; simp only [table,assemble,cache_eq];rfl
  · intro j k _
    exact (congrArg Prod.fst (P.edges_exact h u j k)).symm
  · intro j k _
    exact (congrArg Prod.snd (P.edges_exact h u j k)).symm
end Valid
end Plan
end Insert.Census
end

section
namespace Insert.Census
open Cover Tercio
namespace Plan
variable {m : Nat}
abbrev Net (m : Nat) := Table.System (m+1)
def guess (A : Net m) : Bank (m+1) Int :=
  let step := fun (f : Array Int) (j : State m) =>
    if j = A.top then f else
    let terms := (A.states.filter (A.up j)).map (fun h => A.cost j h / A.e j h + f.getD h.val 0)
    let v := A.rate j + terms.foldl min (terms.headD 0)
    f.setIfInBounds j.val v
  let sol := A.states.reverse.foldl step (Array.replicate (m+1) (0:Int))
  cache (fun i => sol.getD i.val 0)
def localOK (A : Net m) (x : Vec (State m)) (L : State m → Int) : Bool :=
  (L A.top == 0) && (A.rate A.top == 0) &&
  (List.finRange (m+1)).all (fun j =>
    decide (0 ≤ x.u j) && decide (0 ≤ A.rate j) &&
    (List.finRange (m+1)).all (fun h =>
      (!A.up j h) ||
        (decide (0 ≤ A.e j h) &&
         decide (0 ≤ A.e j h * (A.rate j + L h - L j) + A.cost j h))))
theorem local_sound {A : Net m} {x : Vec (State m)} {L : State m → Int}
    (c : localOK A x L = true) :
    (∃ D : Table.Potential A, D.L = L) ∧ A.rate A.top = 0 ∧ ∀ j, 0 ≤ x.u j := by
  simp only [localOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq,Bool.not_eq_true'] at c
  have B (j h : State m) (b : A.up j h = true) :=
    ((c.2 j).2 h).resolve_left (by rw [b];simp)
  exact ⟨⟨⟨L,c.1.1,fun j h b => (B j h b).1,fun _ j _ => (c.2 j).1.2,
    fun _ j h _ b => (B j h b).2⟩,rfl⟩,c.1.2,fun j => (c.2 j).1.1⟩
variable (P : Plan m)
def accepts (fuel : Nat) : Bool :=
  P.shape &&
    (let A := P.table
     let x := P.begin
     let L := (guess A).get
     localOK A x L && (A.engine L).check fuel 1 keys x)
theorem wins {fuel : Nat} (yes : P.accepts fuel = true) :
    P.Valid ∧ P.table.Terminal ∧
    ∀ w : List (State m), w ⊆ keys → w.Pairwise P.table.increasing →
      1 ≤ P.table.run w P.begin := by
  simp only [accepts,Bool.and_eq_true] at yes
  have a := P.shape_ok yes.1
  obtain ⟨⟨D,r⟩,t,u⟩ := local_sound yes.2.1
  have e : P.table.Terminal := ⟨rfl,t⟩
  have check := yes.2.2
  rw [← r] at check
  exact ⟨a,e,Table.Engine.correct (a.increasing.correct D) e check u⟩
theorem margin {d : Word} {fuel : Nat} (yes : P.accepts fuel = true)
    (t : Topological d) (h : d.take P.codes.length = P.codes)
    (v : Absent P.ban (d.drop P.codes.length)) :
    ((outers d P.codes.length).length : Int) ≤
      total (orders d) (P.fee.bill P.codes.length) := by
  obtain ⟨a,e,good⟩ := P.wins yes
  have r : P.codes.length ≤ d.length := by
    have := congrArg List.length h
    rw [List.length_take] at this
    omega
  let B := a.model t r h
  apply B.one_each P.fee (a.agrees t r h)
  intro o exterior
  obtain ⟨ps,tail,encoded,ss,last⟩ := B.tracked (a.stocks t r h) v exterior.has
  have asc : ps.Pairwise (fun i j => InMask (P.mask i) (P.mask j)) :=
    (List.pairwise_append.mp (B.growing encoded)).1
  have sorted : ps.Pairwise P.table.increasing := by
    suffices core : ∀ l : List (State m), l ⊆ keys →
        l.Pairwise (fun i j => InMask (P.mask i) (P.mask j)) →
        l.Pairwise P.table.increasing from core _ ss asc
    intro l
    induction l with
    | nil => intros;exact .nil
    | cons k ks ih =>
      intro p b
      obtain ⟨rel,dn⟩ := List.pairwise_cons.mp b
      refine List.pairwise_cons.mpr ⟨?_,ih (fun {_} g => p (by simp [g])) dn⟩
      intro i mi
      exact ⟨(a.enabled k i).mpr (rel i mi),
        bne_iff_ne.mp (List.mem_filter.mp (p (by simp [mi]))).2⟩
  have done : ∀ k ∈ tail, ∀ j, P.table.active k j = true → j = P.table.top := by
    intro k b j c
    have upper := (a.enabled _ _).mp c
    have eq : P.mask k = P.mask (Fin.last m) := last _ b
    rw [eq] at upper
    exact a.unique j _ (InMask.antisymm (a.bounded j) upper)
  have init : collect (B.beginScores P.fee) = P.begin := (P.begin_exact h rfl).symm
  refine ⟨_,encoded,?_⟩
  rw [e.suffix ps tail done,init]
  exact good ps ss sorted
theorem positive {d : Word} {fuel : Nat} (yes : P.accepts fuel = true)
    (t : Topological d) (h : d.take P.codes.length = P.codes)
    (v : Absent P.ban (d.drop P.codes.length)) :
    0 < total (orders d) (P.fee.bill P.codes.length) := by
  have a := P.margin yes t h v
  have b := List.length_pos_iff.mpr (outers_nonempty t P.codes.length)
  omega
end Plan
end Insert.Census
end

section
namespace Insert
open Tercio
open Tercio.BPoly
open Cover
variable {K S I : Type} {d : Word} {n : Nat} {A : Table K S}
variable {M : Table.Masks A} {ban : List Nat} {types : List K} {p : BPoly K}
namespace Model
variable (B : Model d n A) (F : Tariff) [DecidableEq K]
theorem certified (a : B.Agrees F) (C : B.Catalogue ban M types)
    (v : Absent ban (d.drop n)) (e : A.Terminal)
    (tree : Table.Masks.Tree M (fun _ => true) types (collect (B.beginScores F)) p)
    (sign : Lower (M.Chain types) p 1) :
    ((outers d n).length : Int) ≤ total (orders d) (F.bill n) := by
  apply B.one_each F a
  intro o m
  obtain ⟨z,tail,enc,chain,last⟩ := B.to_chain C v m.has
  exact ⟨_,enc,Table.Masks.exterior_positive tree sign _ chain e tail last⟩
theorem refute (a : B.Agrees F) (C : B.Catalogue ban M types)
    (v : Absent ban (d.drop n)) (e : A.Terminal)
    (tree : Table.Masks.Tree M (fun _ => true) types (collect (B.beginScores F)) p)
    (sign : Lower (M.Chain types) p 1)
    (r : List I) (f : I → Word → Int) (weights : I → Int)
    (hw : ∀ i ∈ r, 0 ≤ weights i) (hi : ∀ i ∈ r, total (orders d) (f i) ≤ 0)
    (rounding : ∀ x ∈ orders d, F.bill n x ≤ total r (fun i => weights i * f i x)) :
    False := by
  have bound := B.certified F a C v e tree sign
  have upper := weighted_upper _ _ _ _ _ hw hi rounding
  have full := List.length_pos_iff.mpr (outers_nonempty B.ord n)
  omega
end Model
end Insert
end

section
namespace Cover
def vote (i j : Nat) (w : List Nat) : Bool := decide (w.idxOf j < w.idxOf i)
def prefixVote (i j p : Nat) (w : List Nat) : Bool :=
  if p.testBit i then false else if p.testBit j then true else vote i j w
theorem vote_cons (i j p a : Nat) (bi : p.testBit i = false) (bj : p.testBit j = false) :
    (vote i j ∘ (a :: ·)) = prefixVote i j (put p a) := by
  funext w
  by_cases u : a = i
  · simp [vote, prefixVote, put_bit, bi, u]
  by_cases v : a = j
  · simp [vote, prefixVote, put_bit, bi, bj, v,show j ≠ i by omega,List.idxOf_cons]
  simp [vote, prefixVote, put_bit,bi,bj,u,v,List.idxOf_cons]
theorem votes_scan (p i j a : Nat) (g : Nat → List (List Nat)) (cs : List Nat)
    (bi : p.testBit i = false) (bj : p.testBit j = false) :
    (scan p g a cs).countP (vote i j) =
    step p (fun q => (g q).countP (prefixVote i j q)) a cs := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    rw [scan, List.countP_append, step, ih]
    split
    · rw [List.countP_map, vote_cons _ _ _ a bi bj]
    · rfl
theorem votes_words (d : List Nat) (i j k p : Nat) :
    (words d k p).countP (prefixVote i j p) = invCount d i j k p := by
  induction k generalizing p with
  | zero =>
    cases bi : p.testBit i <;> cases bj : p.testBit j <;> simp [bi,bj,words,invCount,prefixVote,vote]
  | succ k ih =>
    rw [invCount]
    cases bi : p.testBit i with
    | true =>
      simp only [ite_true]
      exact List.countP_eq_zero.mpr (by simp [prefixVote,bi])
    | false =>
      cases bj : p.testBit j with
      | true =>
        simp only [Bool.false_eq_true,ite_false,ite_true]
        rw [← length_words]
        exact List.countP_eq_length.mpr (by simp [prefixVote,bi,bj])
      | false =>
        have e : prefixVote i j p = vote i j := by funext; simp [prefixVote,bi,bj]
        rw [words,e,votes_scan _ _ _ _ _ _ bi bj]
        simp only [ih,Bool.false_eq_true,ite_false]
theorem votes_orders (d : List Nat) (i j : Nat) :
    (orders d).countP (vote i j) = invCount d i j d.length 0 := by
  have e : prefixVote i j 0 = vote i j := by funext; simp [prefixVote]
  rw [← e]
  exact votes_words _ _ _ _ _
def Third (d : List Nat) : Prop :=
  ∀ i j, i < j → j < d.length →
    3 * (orders d).countP (vote i j) ≤ (orders d).length
theorem third_iff (d : List Nat) : Third d ↔ Minority d := by
  simp only [Third,Minority,votes_orders,length_orders]
end Cover
end

section
namespace Insert
open Cover
open Tercio
def raiseCode (c : Nat) := 2*c+1
def pad (d : Word) : Word := 0::d.map raiseCode
def shift (w : Word) : Word := 0::w.map Nat.succ
@[simp] theorem padded_length (d : Word) : (pad d).length = d.length+1 := by simp [pad]
@[simp] theorem shift_length (w : Word) : (shift w).length = w.length+1 := by simp [shift]
@[simp] theorem bit_low (c : Nat) : (raiseCode c).testBit 0 = true := by
  rw [Nat.testBit_zero]
  simp [raiseCode]
@[simp] theorem bit_high (c i : Nat) : (raiseCode c).testBit (i+1) = c.testBit i := by
  rw [Nat.testBit_succ, show raiseCode c / 2 = c by unfold raiseCode;omega]
@[simp] theorem pad_get (d : Word) (i : Nat) (h : i+1 < (pad d).length) :
    (pad d)[i+1] = raiseCode (d[i]'(by simpa using h)) := by
  simp [pad]
theorem raise_and (c p : Nat) : raiseCode c &&& raiseCode p = raiseCode (c &&& p) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i <;> simp only [Nat.testBit_and,bit_low,bit_high] <;> rfl
theorem raise_put (p i : Nat) : put (raiseCode p) (i+1) = raiseCode (put p i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases j <;> simp only [put_bit,bit_low,bit_high] <;> simp
theorem raise_inj {p q : Nat} : raiseCode p = raiseCode q ↔ p = q := by
  unfold raiseCode;omega
theorem pad_order {d : Word} (t : Topological d) : Topological (pad d) := by
  constructor
  · intro i hi
    cases i with
    | zero => simp [pad]
    | succ i =>
      have u := t.earlier i (by simpa using hi)
      rw [pad_get,Nat.pow_succ]
      unfold raiseCode
      omega
  · intro i hi j hj b k c
    cases i with
    | zero => simp [pad] at c
    | succ i =>
      cases j with
      | zero => simp [pad] at b
      | succ j =>
        rw [pad_get,bit_high] at b
        rw [pad_get] at c ⊢
        cases k with
        | zero => exact bit_low _
        | succ k =>
          rw [bit_high] at c ⊢
          exact t.transitive _ _ _ _ b _ c
theorem shifted_ok {d w : Word} {p : Nat} :
    WordOK (pad d) (raiseCode p) (w.map Nat.succ) ↔ WordOK d p w := by
  induction w generalizing p with
  | nil => simp [WordOK]
  | cons i w ih =>
    rw [List.map_cons,legal_cons,legal_cons]
    constructor
    · rintro ⟨h,a,b,c⟩
      rw [pad_get,raise_and,raise_inj] at b
      rw [bit_high] at a
      rw [raise_put,ih] at c
      exact ⟨_,a,b,c⟩
    · rintro ⟨h,a,b,c⟩
      exact ⟨by simpa using h, by rw [bit_high,a],
        by rw [pad_get,raise_and,b],by rw [raise_put,ih];exact c⟩
theorem pad_ok {d w : Word} : WordOK (pad d) 0 (shift w) ↔ WordOK d 0 w := by
  rw [shift,legal_cons]
  exact ⟨fun h => shifted_ok.mp h.choose_spec.2.2, fun h =>
    ⟨by simp, by decide, by simp [pad], shifted_ok.mpr h⟩⟩
theorem only_positive {w : Word} (h : 0 ∉ w) : ∃ v : Word, w = v.map Nat.succ := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons i w ih =>
    simp at h
    obtain ⟨v,rfl⟩ := ih h.2
    cases i with
    | zero => exact False.elim (h.1 rfl)
    | succ i => exact ⟨i::v,rfl⟩
theorem starts_zero {d : Word} {x : Nat} {xs : Word}
    (h : WordOK (pad d) 0 (x::xs)) : x = 0 := by
  obtain ⟨a,_,b,_⟩ := legal_cons.mp h
  cases x with
  | zero => rfl
  | succ x =>
    rw [pad_get] at b
    have := included.mp b 0 (bit_low _)
    contradiction
theorem unpad {d w : Word} (a : w ∈ orders (pad d)) : ∃ v, v ∈ orders d ∧ shift v = w := by
  have b := mem_words.mp a
  cases w with
  | nil => simp at b
  | cons x w =>
    have e := starts_zero b.2
    subst x
    obtain ⟨v,rfl⟩ := only_positive (List.nodup_cons.mp b.2.1).1
    exact ⟨v,mem_words.mpr ⟨by simpa using b.1,pad_ok.mp b.2⟩,rfl⟩
theorem pad_orders (d : Word) : ((orders d).map shift).Perm (orders (pad d)) := by
  refine same (map_unique (nodup_orders d) ?_) (nodup_orders _) ?_
  · intro a _ b _ e
    have v := congrArg (List.map Nat.pred) (List.cons.inj e).2
    simpa [List.map_map, Function.comp_def] using v
  · intro w
    rw [List.mem_map]
    constructor
    · rintro ⟨v,m,rfl⟩
      have u := mem_words.mp m
      exact mem_words.mpr ⟨by simp [u.1],pad_ok.mpr u.2⟩
    exact unpad
theorem shift_pos (w : Word) (x : Nat) : (shift w).idxOf (x+1) = w.idxOf x + 1 := by
  have h : (w.map Nat.succ).idxOf (x+1) = w.idxOf x := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons,List.idxOf_cons,List.idxOf_cons (xs:=w),ih]
      simp
  rw [shift,List.idxOf_cons,h]
  simp
theorem shift_vote (w : Word) (i j : Nat) : vote (i+1) (j+1) (shift w) = vote i j w := by
  simp [vote,shift_pos]
theorem pad_ban (d : Word) (n : Nat) : Absent [0] ((pad d).drop (n+1)) := by
  intro i m
  have h : i = 0 := by simpa using m
  subst i
  change 0 ∉ (d.map raiseCode).drop n
  intro b
  have v := List.mem_of_mem_drop b
  simp [raiseCode] at v
theorem pad_total (d : Word) (f : Word → Int) :
    total (orders (pad d)) f = total (orders d) (f ∘ shift) := by
  rw [← mass_map,mass_perm ((pad_orders d).symm.map _),List.map_map,mass_map]
end Insert
end

section
namespace Insert.Tariff
open Tercio Cover
def zero : Tariff := ⟨fun _ => 0,fun _ _ => 0,fun _ => 0,0⟩
def join (f g : Tariff) : Tariff :=
  ⟨fun p => f.rate p + g.rate p,fun p i => f.edge p i + g.edge p i,
   fun p => f.mark p + g.mark p,f.fixed + g.fixed⟩
def mul (c : Int) (f : Tariff) : Tariff :=
  ⟨fun p => c*f.rate p,fun p i => c*f.edge p i,fun p => c*f.mark p,c*f.fixed⟩
def base (c : Int) (r : Nat → Int) : Tariff :=
  ⟨r,fun _ _ => 0,fun _ => 0,c⟩
theorem zero_fees (n p : Nat) (w : Word) : zero.fees n p w = 0 := by
  induction w generalizing p with
  | nil => rfl
  | cons i l ih => simp only [fees,ih];simp [zero]
theorem zero_bill (n : Nat) (w : Word) : zero.bill n w = 0 := by
  simp only [bill,zero_fees];rfl
theorem join_fees (f g : Tariff) (n p : Nat) (w : Word) :
    (join f g).fees n p w = f.fees n p w + g.fees n p w := by
  induction w generalizing p with
  | nil => rfl
  | cons i l ih =>
    simp only [fees,ih];simp only [join]
    split <;> omega
theorem join_bill (f g : Tariff) (n : Nat) (w : Word) :
    (join f g).bill n w = f.bill n w + g.bill n w := by
  simp only [bill,join_fees];simp only [join];omega
theorem mul_fees (c : Int) (f : Tariff) (n p : Nat) (w : Word) :
    (mul c f).fees n p w = c*f.fees n p w := by
  induction w generalizing p with
  | nil => simp [fees]
  | cons i l ih =>
    simp only [fees,ih];simp only [mul]
    split <;> simp only [Int.mul_add]
theorem mul_bill (c : Int) (f : Tariff) (n : Nat) (w : Word) :
    (mul c f).bill n w = c*f.bill n w := by
  simp only [bill,mul_fees];simp only [mul,Int.mul_add]
variable {α : Type}
def mix (F : α → Tariff) : List (Nat × α) → Tariff
  | [] => zero
  | (k,i)::l => join (mul k (F i)) (mix F l)
theorem mixture (F : α → Tariff) (l : List (Nat × α))
    (d : Word) (n : Nat)
    (bounds : ∀ a ∈ l, total (orders d) ((F a.2).bill n) ≤ 0) :
    total (orders d) ((mix F l).bill n) ≤ 0 := by
  induction l with
  | nil =>
    rw [mix,total_zero _ (zero_bill _)]
  | cons a l ih =>
    obtain ⟨k,i⟩ := a
    have e : (mix F ((k,i)::l)).bill n =
        fun w => k*(F i).bill n w + (mix F l).bill n w := by
      funext w
      rw [mix,join_bill,mul_bill]
    rw [e,total_add,total_mul]
    have left := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k)
      (bounds (k,i) (by simp))
    have right := ih (fun a h => bounds a (by simp [h]))
    exact Int.add_nonpos left right
end Insert.Tariff
end

section
namespace Insert.Tariff
open Tercio Cover
structure Saved (α : Type) where
  data : Array (Option α)
  original : Nat → α
variable {α : Type}
def remember (n : Nat) (keys : Word) (f : Nat → α) : Saved α :=
  let v := keys.foldl (fun (t : Array (Option α)) i => t.setIfInBounds i (some (f i)))
    (Array.replicate n none)
  ⟨v,f⟩
def Saved.get (s : Saved α) (j : Nat) : α :=
  match s.data[j]? with
  | some (some a) => a
  | _ => s.original j
private theorem kept (l : Word) (f : Nat → α) (a : Array (Option α))
    (p : ∀ i x, a[i]? = some (some x) → x = f i) :
    ∀ i x, (l.foldl (fun (t : Array (Option α)) j => t.setIfInBounds j (some (f j))) a)[i]? =
      some (some x) → x = f i := by
  induction l generalizing a with
  | nil => exact p
  | cons j l ih =>
    rw [List.foldl_cons]
    apply ih
    intro i x e
    rw [Array.getElem?_setIfInBounds] at e
    split at e
    · next eq =>
      subst j
      split at e
      · exact (Option.some.inj (Option.some.inj e)).symm
      · contradiction
    · exact p i x e
@[simp] theorem remember_get (n : Nat) (keys : Word) (f : Nat → α) :
    (remember n keys f).get = f := by
  funext i
  have inv : ∀ j x, (remember n keys f).data[j]? = some (some x) → x = f j := by
    apply kept
    intro j x
    rw [Array.getElem?_replicate];split <;> simp
  unfold Saved.get
  split
  · next a e => exact inv i a e
  · rfl
def assemble {n : Nat} (F : Tariff) (r s : Saved Int) (e : Saved (Bank n Int)) :
    Tariff :=
  ⟨r.get,fun p i => if h : i < n then (e.get p).get ⟨i,h⟩ else F.edge p i,s.get,F.fixed⟩
def memo (d : Word) (F : Tariff) : Tariff :=
  let m := 2 ^ d.length
  let keys := ideals d
  let r := remember m keys F.rate
  let s := remember m keys F.mark
  let e := remember m keys (fun p => cache (fun i : Fin d.length => F.edge p i.val))
  assemble F r s e
theorem memo_eq (d : Word) (F : Tariff) : memo d F = F := by
  simp only [memo,assemble,remember_get,cache_eq]
  have h : (fun p i => if _h : i < d.length then
      F.edge p (Fin.mk i _h : Fin d.length).val else F.edge p i) = F.edge := by
    funext p i
    split <;> rfl
  rw [h]
end Insert.Tariff
end

section
namespace Insert.Census
open Cover Tercio
inductive Atom where
  | height (i : Nat)
  | vote (i j : Nat)
  | successor (i : Nat)
  | gap (i j : Nat)
  | nested (i j : Nat)
  | both (i j : Nat)
  | wait (i j k : Nat)
  | slope (i j : Nat)
  | late (C j : Nat)
  deriving Repr, DecidableEq
abbrev Weights := List (Nat × Atom)
structure Scene where
  stem : Word
  request : Request
namespace Scene
variable (s : Scene)
def aug : Bool := s.request.need.contains 0
def extra : Nat := if s.aug then 1 else 0
def codes : Word := if s.aug then pad s.stem else s.stem
def bans : Word := if s.aug then [0] else s.request.ban
def live : Bool := s.aug || s.request.ban.contains 0
def fits (d : Word) : Prop :=
  ∃ us, d = s.stem ++ us ∧ us ≠ [] ∧ Fits s.request us
def earlier (i : Nat) : Nat := s.codes.getD i 0
def eligible (i : Nat) : Bool := decide (s.extra ≤ i ∧ i < s.codes.length)
def pair (i j : Nat) : Bool := s.eligible i && s.eligible j && decide (i < j)
def parallel (i j : Nat) : Bool := s.pair i j && !(s.earlier j).testBit i
def after (i : Nat) : Word :=
  (List.range s.codes.length).filter (fun j => (s.earlier j).testBit i)
def available : Atom → Bool
  | .height i => s.eligible i
  | .vote i j | .slope i j | .both i j => s.parallel i j
  | .wait i j k => s.parallel i j && (k == i || k == j)
  | .successor i => s.eligible i && !(s.after i).isEmpty
  | .gap i j => s.pair i j
  | .nested i j => s.parallel i j && sub (s.earlier j) (s.earlier i)
  | .late c j => !s.aug && s.request.need.contains c &&
      decide (0 < c ∧ c < 2 ^ (s.codes.length-1) ∧ 1 ≤ j ∧ j ≤ s.codes.length)
def ceiling (a b : Int) : Int := -((-a) / b)
def offset (i : Nat) : Int :=
  ceiling (30000 * (20000*(i:Int)+60948)) 27345
def heightCap (i : Nat) : Int :=
  let j := i+1-s.extra
  let direct := 30000*(j:Int)+50640
  if s.aug then 30000 + min direct (offset j)
  else if s.stem.count 0 = 2 ∧ i = 0 then 45000 else direct
def spacing (k : Nat) : Int :=
  max (20000*(k:Int)) (max (22500*(k:Int)-5000) (30000*(k:Int)-101280))
def lag (p i : Nat) : Int := if p.testBit i then 0 else 1
def missing (p c : Nat) : Int := if sub c p then 0 else 1
def waiting (p i : Nat) : Int := lag p i - missing p (s.earlier i)
def between (i j : Nat) : Nat :=
  (List.range s.codes.length).countP (fun k =>
    (s.earlier i).testBit k && sub (s.earlier j) (s.earlier k))
def voteFee (i j : Nat) : Tariff :=
  ⟨fun _ => 0,fun p a => if a == j && !p.testBit i then 1 else 0,fun _ => 0,0⟩
def diff (i j : Nat) (p : Nat) : Int := 30000*(lag p i-lag p j)
def multiplicity (c j : Nat) : Int :=
  let d := j - (List.range s.codes.length).countP (fun k => c.testBit k)
  if d < 3 then 0 else 25000*((d:Int)+3)
def correction (c j p : Nat) : Int :=
  let k := s.multiplicity c j
  if k = 0 then 0 else
  if !sub c p then k else
  if !p.testBit (s.codes.length-1) then 0 else
  let words := blocks s.codes s.codes.length 0 p
  let bad := words.countP fun u =>
    !sub c (carry 0 (u.takeWhile (fun i => i != s.codes.length-1)))
  ceiling (k*(bad:Int)) words.length
def rateRow : Atom → Tariff
  | .height i =>
    .base (-s.heightCap i) (fun p => 30000*lag p i)
  | .vote i j =>
    .join (.mul 90000 (voteFee i j)) (.base (-30000) (fun _ => 0))
  | .successor i =>
    .base 0 (fun p =>
      30000*(lag p i + s.waiting p i -
        (if (s.after i).any (fun j => p.testBit j) then 0 else 1)))
  | .gap i j =>
    .base (spacing (j-i)) (diff i j)
  | .nested i j =>
    .base (10000+7500*(s.between i j:Int))
      (fun p => diff i j p + 7500*(lag p i - missing p (s.earlier j)))
  | .both i j =>
    .base 11610 (fun p => diff i j p + 2205*(s.waiting p i + s.waiting p j))
  | .wait i j k =>
    .base 13590 (fun p => diff i j p + 2814*s.waiting p k)
  | .slope i j =>
    .join (.base 70000 (diff i j)) (.mul (-150000) (voteFee i j))
  | .late c j =>
    ⟨fun p => 30000*lag p (j-1) - 8059*missing p c,fun _ _ => 0,
      fun p => -s.correction c j p,-offset j⟩
def error : Atom → Int
  | .height i =>
    if s.aug then 300 else if s.stem.count 0 = 2 ∧ i = 0 then 3 else 0
  | .vote .. => 3
  | .gap i j => 8*((j-i : Nat) : Int)
  | .nested .. => 100
  | .slope .. => 1
  | .late .. => 300
  | _ => 0
def due : Weights → Int
  | [] => 0
  | (k,a)::l => (k:Int) * (3 * s.error a) + due l
def discount (w : Weights) : Int := (-s.due w) / 10000
def formula (w : Weights) : Tariff :=
  Tariff.memo s.codes (Tariff.join (.base (s.discount w) (fun _ => 0)) (Tariff.mix s.rateRow w))
def valid (w : Weights) : Bool :=
  s.live && decide (s.stem.length ≤ 12) && w.all (fun a => s.available a.2)
end Scene
end Insert.Census
end

section
namespace Insert.Census
open Cover Tercio
def arrange (d ban : Word) (f : Tariff) : Σ m, Plan m :=
  let ids := ideals d
  let allowed := ids.filter (fun i => !(ban.contains i))
  let a := (ids.filter (fun p => allowed.any (fun k => sub k p))).toArray
  ⟨a.size - 1,d,ban,f,fun i => a.getD i.val 0⟩
namespace Scene
variable (s : Scene)
def ambient (d : Word) : Word := if s.aug then pad d else d
def test (t : Nat) (w : Weights) : Bool :=
  s.valid w && (arrange s.codes s.bans (s.formula w)).2.accepts t
variable {d : Word}
theorem order (t : Topological d) : Topological (s.ambient d) := by
  unfold ambient
  split
  · exact pad_order t
  · exact t
theorem first (h : s.fits d) : (s.ambient d).take s.codes.length = s.codes := by
  obtain ⟨us,rfl,_,_⟩ := h
  cases b : s.aug
  · simp [codes,ambient,b]
  · have a : pad (s.stem ++ us) = pad s.stem ++ us.map raiseCode := by simp [pad]
    simp [codes,ambient,b,a]
theorem absent (h : s.fits d) : Absent s.bans ((s.ambient d).drop s.codes.length) := by
  cases b : s.aug
  · obtain ⟨us,rfl,_,a,_⟩ := h
    simpa [codes,bans,ambient,b] using a
  · simpa [codes,bans,ambient,b] using pad_ban d s.stem.length
theorem gain (t : Topological d) (h : s.fits d) {fuel : Nat} {w : Weights}
    (pass : s.test fuel w = true) :
    0 < total (orders (s.ambient d)) ((s.formula w).bill s.codes.length) := by
  rw [test,Bool.and_eq_true] at pass
  exact Plan.positive _ pass.2 (s.order t) (s.first h) (s.absent h)
end Scene
def Estimates (d : Word) : Prop :=
  ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d →
    ∀ a : Atom, s.available a = true →
      10000 * total (orders (s.ambient d)) ((s.rateRow a).bill s.codes.length) ≤
        (3 * s.error a) * ((orders (s.ambient d)).length : Int)
theorem Scene.sum_due (s : Scene) (w : Weights) (l : List Word)
    (bounds : ∀ a ∈ w, 10000 * total l ((s.rateRow a.2).bill s.codes.length) ≤
                  (3 * s.error a.2) * (l.length : Int)) :
    10000 * total l ((Tariff.mix s.rateRow w).bill s.codes.length) ≤
      s.due w * (l.length : Int) := by
  induction w with
  | nil => simp only [Tariff.mix,total_zero _ (Tariff.zero_bill _),due]; omega
  | cons a w ih =>
    obtain ⟨k,i⟩ := a
    have e : (Tariff.mix s.rateRow ((k,i)::w)).bill s.codes.length =
        fun x => k*(s.rateRow i).bill s.codes.length x +
                 (Tariff.mix s.rateRow w).bill s.codes.length x := by
      funext x
      rw [Tariff.mix,Tariff.join_bill,Tariff.mul_bill]
    have b := Int.mul_le_mul_of_nonneg_left (bounds (k,i) (by simp)) (Int.natCast_nonneg k)
    have c := ih (fun a h => bounds a (by simp [h]))
    rw [e,total_add,total_mul,due,Int.mul_add,Int.mul_left_comm,Int.add_mul,Int.mul_assoc]
    exact Int.add_le_add b c
theorem constant_bill (z : Int) (n : Nat) (l : List Word) :
    total l ((Tariff.base z (fun _ => 0)).bill n) = z * (l.length:Int) := by
  have eq (w : Word) : (Tariff.base z (fun _ => 0)).bill n w = z := by
    have e (p : Nat) : (Tariff.base z (fun _ => 0)).fees n p w = 0 := by
      induction w generalizing p with
      | nil => rfl
      | cons i l ih => simp only [Tariff.fees,ih]; simp [Tariff.base]
    simp only [Tariff.bill,e];simp [Tariff.base]
  induction l with
  | nil => simp [total]
  | cons i l ih => rw [total,eq,ih];simp [Int.mul_add,Int.add_comm]
theorem Scene.exclude {d : Word} (s : Scene) (t : Topological d) (h : s.fits d)
    (u : Estimates d) {fuel : Nat} {w : Weights} (pass : s.test fuel w = true) : False := by
  have above := s.gain t h pass
  rw [Scene.formula,Tariff.memo_eq] at above
  simp only [Scene.test,Scene.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  let l := orders (s.ambient d)
  have low := s.sum_due w l
    (fun v b => u s pass.1.1.1 pass.1.1.2 h v.2 (pass.1.2 v b))
  have rounded : 10000 * s.discount w ≤ -s.due w := by unfold discount; omega
  have smaller := Int.mul_le_mul_of_nonneg_right rounded (Int.natCast_nonneg l.length)
  rw [Int.mul_assoc,Int.neg_mul] at smaller
  have split (f g : Tariff) :
      total l ((Tariff.join f g).bill s.codes.length) =
      total l (f.bill s.codes.length) + total l (g.bill s.codes.length) := by
    rw [← total_add]
    exact total_congr _ (Tariff.join_bill f g _)
  rw [split,constant_bill] at above
  omega
end Insert.Census
end

section
namespace Cover
def Crosses (d : List Nat) (k : Nat) : Prop :=
  ∃ (i j : Nat) (hj : j < d.length), i < k ∧ k ≤ j ∧ d[j].testBit i = false
theorem after_one {d : List Nat} (t : Topological d) (c : Crosses d 1) :
    0 ∈ d.drop 1 := by
  apply Classical.byContradiction
  intro no
  have above (i : Nat) (hi : i < d.length) (b : 1 ≤ i) : d[i].testBit 0 = true := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have nz : d[i] ≠ 0 := by
        intro e
        apply no
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
        exact List.mem_iff_getElem.mpr ⟨k,by rw [List.length_drop]; omega,
          List.getElem_drop.trans e⟩
      have someBit : ∃ j, d[i].testBit j = true := by
        apply Classical.byContradiction
        intro h
        apply nz
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.zero_testBit]
        cases w : d[i].testBit j with
        | false => rfl
        | true => exact False.elim (h ⟨_,w⟩)
      obtain ⟨j,bj⟩ := someBit
      by_cases a : j = 0
      · exact a ▸ bj
      have before : j < i := by
        by_cases q : j < i
        · exact q
        · have u := Nat.lt_of_lt_of_le (t.earlier i hi)
              (Nat.pow_le_pow_right (by decide) (by omega : i ≤ j))
          rw [Nat.testBit_lt_two_pow u] at bj
          contradiction
      have hj := Nat.lt_trans before hi
      exact t.transitive _ hj _ hi bj 0 (ih _ before hj (by omega))
  obtain ⟨i,j,hj,u,b,v⟩ := c
  rw [show i = 0 by omega,above _ hj b] at v
  contradiction
theorem after_three {d : List Nat} (c : Crosses d 3) : NoCut d := by
  obtain ⟨i,j,hj,u,b,v⟩ := c
  refine ⟨_,grab _ b hj,?_⟩
  intro e
  have t := congrArg (fun x : Nat => x.testBit i) e
  simp only [Nat.testBit_and,v,Bool.false_and] at t
  have f : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases f with rfl|rfl|rfl <;> contradiction
end Cover
end

section
namespace Insert.Census
open Cover
def Exhaustion : Prop := ∀ {d : Word}, Topological d → 13 ≤ d.length →
    Crosses d 1 → UniqueChild d → Estimates d → False
end Insert.Census
end

section
namespace Gap
open Cover Tercio Insert
variable {d u w : Word} {k p j : Nat}
theorem early_word (v : WordOK d p w) (a : j ∈ w) :
    ∃ r : Word, WordOK d (put p j) r ∧ r.length + 1 = w.length ∧
                   r.insertIdx (w.idxOf j) j = w := by
  induction w generalizing p with
  | nil => simp at a
  | cons i l ih =>
    obtain ⟨b,off,inside,h⟩ := legal_cons.mp v
    by_cases hj : i = j
    · subst i
      exact ⟨l,h,rfl,by simp⟩
    obtain ⟨r,z,t,g⟩ := ih h (by simpa [Ne.symm hj] using a)
    have c : put (put p i) j = put (put p j) i := by
      unfold put
      rw [Nat.or_assoc,Nat.or_comm (2^i),← Nat.or_assoc]
    rw [c] at z
    refine ⟨i::r,legal_cons.mpr ⟨b,?_,?_,z⟩,by simp [t],?_⟩
    · simp [put_bit,off,Ne.symm hj]
    · apply included.mpr
      intro q m
      simp [put_bit,included.mp inside q m]
    · simp [List.idxOf_cons,hj,g]
theorem part_count (l : List Word) (f : Word → Bool) :
    (l.filter f).length + (l.filter fun r => !f r).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases a : f i <;> simp [a] <;> omega
theorem attach_len (v : List Word) (j : Nat) (s : Word) :
    (s.flatMap fun i => v.map (fun r => r.insertIdx i j)).length = s.length * v.length := by
  induction s with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,
                             List.length_cons,Nat.succ_mul,Nat.add_comm]
def atMost (d : Word) (i m : Nat) : Prop :=
  total (orders d) (fun w => (w.idxOf i:Int)+1) ≤ (m:Int) * ((orders d).length:Int)
theorem tail (l : List Word) (j L : Nat) :
    ((L*((l.filter (fun w => decide (L ≤ w.idxOf j))).length) : Nat):Int) ≤
      total l (fun w => (w.idxOf j:Int)+1) := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    rw [total,List.filter_cons]
    split
    · rename_i h
      rw [List.length_cons,Nat.mul_succ]
      simp only [decide_eq_true_eq] at h
      omega
    · omega
theorem force_general (L : Nat) (v : j < d.length) (h : j ∉ u)
    (emb : ∀ r ∈ words d (k+1) p, u ++ r ∈ orders d)
    (cost : atMost d j 37) :
    L * count d (k+1) p ≤ L * (L * count d k (put p j)) + 37 * count d d.length 0 := by
  let l := words d (k+1) p
  let f (r : Word) := decide (r.idxOf j < L)
  let a := words d k (put p j)
  let xs := (List.range L).flatMap (fun i => a.map fun r => r.insertIdx i j)
  have ss : l.filter f ⊆ xs := by
    intro w m
    obtain ⟨g,b⟩ := List.mem_filter.mp m
    obtain ⟨e,z⟩ := mem_words.mp g
    have mem : j ∈ w := (List.mem_append.mp (every_index (emb w g) v)).resolve_left h
    obtain ⟨r,s,t,c⟩ := early_word z mem
    exact List.mem_flatMap.mpr ⟨w.idxOf j, List.mem_range.mpr (of_decide_eq_true b),
      List.mem_map.mpr ⟨r, mem_words.mpr ⟨by omega,s⟩,c⟩⟩
  have early := List.Nodup.length_le_of_subset ((nodup_words _ _ _).filter f) ss
  have xn : xs.length = L * count d k (put p j) := by
    simp only [xs,a,attach_len,List.length_range,length_words]
  rw [xn] at early
  let b := l.filter fun r => !f r
  let y := (orders d).filter fun w => decide (L ≤ w.idxOf j)
  have nd : (b.map (u ++ ·)).Nodup :=
    List.Pairwise.map _ (fun _ _ g e => g (List.append_cancel_left e))
      ((nodup_words _ _ _).filter _)
  have z : b.map (u ++ ·) ⊆ y := by
    intro w m
    obtain ⟨r,g,rfl⟩ := List.mem_map.mp m
    obtain ⟨good,ht⟩ := List.mem_filter.mp g
    refine List.mem_filter.mpr ⟨emb r good,?_⟩
    simp only [f,Bool.not_eq_true',decide_eq_false_iff_not] at ht
    simp only [List.idxOf_append,h,ite_false,decide_eq_true_eq]
    omega
  have late := nd.length_le_of_subset z
  rw [List.length_map] at late
  have low : (↑(L*y.length) : Int) ≤ _ := Int.le_trans (tail (orders d) j L) cost
  have a1 := Nat.mul_le_mul_left L early
  have a2 := Nat.mul_le_mul_left L late
  have eq : (l.filter f).length + b.length = count d (k+1) p :=
    (part_count l f).trans (length_words _ _ _)
  rw [← eq,Nat.mul_add,← length_orders]
  exact Nat.add_le_add a1 (Nat.le_trans a2 (by omega))
end Gap
end

section
namespace Gap
open Cover Tercio Insert
variable {d u w s : Word} {k p j : Nat}
def Rare (d : Word) : Prop :=
  ∀ i j, i < j → j < d.length →
    300000000 * (orders d).countP (vote i j) ≤ 100000003 * (orders d).length
def Early (d : Word) : Prop :=
  ∀ j (v : j < d.length), d[j] < 8 → atMost d j 37
theorem cheap (c : Early (opening s)) (small : p < 8) (m : p ∈ s)
    (u : Word) (low : ∀ i ∈ u, i < 3)
    (emb : ∀ r ∈ words (opening s) (k+1) p, u ++ r ∈ orders (opening s)) :
    256 * count (opening s) (k+1) p ≤
      65536 * step p (count (opening s) k) 3 s + 37 * count (opening s) (s.length+3) 0 := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp m
  have v : 3+i < (opening s).length := by simp [opening]; omega
  have same : (opening s)[3+i] = p := by rw [List.getElem_drop' v];exact e
  have co := c (3+i) v (by rwa [same])
  have off : p.testBit (3+i) = false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show p < 2 ^ 3 from small)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 3 i)))
  have ge := step_ge p (count (opening s) k) s 3 i hi off (by rw [e];simp)
  have cost := force_general 256 v (fun h => by have := low _ h;omega) emb co
  change _ ≤ _ + 37 * count (opening s) (s.length+3) 0 at cost
  omega
theorem start2 (w : Word) (h : w ∈ words (opening s) (s.length+2) 2) :
    [1] ++ w ∈ orders (opening s) := by
  obtain ⟨e,b⟩ := mem_words.mp h
  exact mem_words.mpr ⟨by simp [e,opening],legal_cons.mpr ⟨by simp [opening],rfl,by simp +decide [opening],b⟩⟩
theorem start12 (w : Word) (h : w ∈ words (opening s) (s.length+1) 3) :
    [0,1] ++ w ∈ orders (opening s) := by
  obtain ⟨e,b⟩ := mem_words.mp h
  exact mem_words.mpr ⟨by simp [e,opening],legal_cons.mpr ⟨by simp [opening],rfl,by simp [opening],
    legal_cons.mpr ⟨by simp [opening],rfl,by simp +decide [opening],b⟩⟩⟩
theorem start13 (w : Word) (h : w ∈ words (opening s) (s.length+1) 5) :
    [0,2] ++ w ∈ orders (opening s) := by
  obtain ⟨e,b⟩ := mem_words.mp h
  exact mem_words.mpr ⟨by simp [e,opening],legal_cons.mpr ⟨by simp [opening],rfl,by simp [opening],
    legal_cons.mpr ⟨by simp [opening],rfl,by simp +decide [opening],b⟩⟩⟩
def Few (d : Word) : Prop :=
  ∀ i j, i < j → j < d.length →
    300000000 * invCount d i j d.length 0 ≤ 100000003 * count d d.length 0
theorem few {d} (v : Rare d) : Few d := by
  simpa only [Rare,votes_orders,length_orders,Few] using v
theorem left_minor {tail : List Nat} (q : Few (opening tail)) :
    300000000 * count (opening tail) (tail.length+2) 2 ≤
      100000003 * count (opening tail) (tail.length+3) 0 := by
  have a := q 0 1 (by decide) (by simp [opening])
  change 300000000 * invCount (opening tail) 0 1 (tail.length+3) 0 ≤ _ at a
  rw [invCount] at a
  simp only [show Nat.testBit 0 0 = false by decide, show Nat.testBit 0 1 = false by decide,
    Bool.false_eq_true, ite_false, mass0] at a
  have e : invCount (opening tail) 0 1 (tail.length+2) 2 =
      count (opening tail) (tail.length+2) 2 := by rw [invCount]; rfl
  rw [e] at a
  change _ ≤ 100000003 * count (opening tail) (tail.length+3) 0 at a
  omega
theorem right_minor {tail : List Nat} (q : Few (opening tail)) :
    300000000 * count (opening tail) (tail.length+1) 5 ≤
      100000003 * count (opening tail) (tail.length+3) 0 := by
  have a := q 1 2 (by decide) (by simp [opening])
  change 300000000 * invCount (opening tail) 1 2 (tail.length+3) 0 ≤ _ at a
  rw [invCount] at a
  simp only [show Nat.testBit 0 1 = false by decide, show Nat.testBit 0 2 = false by decide,
    Bool.false_eq_true, ite_false, mass0] at a
  have e : invCount (opening tail) 1 2 (tail.length+2) 1 =
      step 1 (invCount (opening tail) 1 2 (tail.length+1)) 0 (opening tail) := by
    rw [invCount]; rfl
  rw [e, mass1] at a
  have f : invCount (opening tail) 1 2 (tail.length+1) 5 =
      count (opening tail) (tail.length+1) 5 := by rw [invCount]; rfl
  rw [f] at a
  change _ ≤ 100000003 * count (opening tail) (tail.length+3) 0 at a
  omega
end Gap
end

section
namespace Gap
open Cover Tercio Insert Insert.Census
theorem small_error (n a b c e : Nat) (all : a+b+c=n) (sum : b+e=a)
    (left : 300000000*a ≤ 100000003*n) (right : 300000000*c ≤ 100000003*n) :
    300000000*a ≥ 99999994*n ∧ 300000000*b ≥ 99999994*n ∧
    300000000*c ≥ 99999994*n ∧ 100000000*e ≤ 3*n ∧
    100000000*b ≤ 100000000*c+3*n ∧ 100000000*c ≤ 100000000*b+3*n := by
  omega
theorem expense (n x e : Nat) (pos : 0 < n) (large : 300000000*x ≥ 99999994*n)
    (cheap : 256*x ≤ 65536*e+37*n) : 3*n < 100000000*e := by omega
theorem unique {d : Word} (top : Topological d) (cross : Crosses d 3)
    (rare : Rare d) (early : Early d) : UniqueChild d := by
  intro s eq a b
  subst d
  let d := opening s
  let n := s.length
  have t : Topological d := top
  have cost : Early d := early
  have q : Few d := few rare
  have pos : 0 < count d (n+3) 0 :=
    count_pos t (by rw [pop_zero]; exact Nat.le_refl _)
  have z0 := step_zero 0 (count d (n+2)) 3 (tail := s) (by
    intro c hc he
    have := step_small he
    exact a (by rwa [← show c = 0 by omega]))
  have z1 := step_zero 1 (count d (n+1)) 3 (tail := s) (by
    intro c hc he
    have := step_small he
    have k : c = 0 ∨ c = 1 := by omega
    grind)
  have u : count d (n+3) 0 = count d (n+2) 1 + count d (n+2) 2 := by
    rw [count]
    exact (mass0 s _).trans (by rw [z0,Nat.add_zero])
  have v : count d (n+2) 1 = count d (n+1) 3 + count d (n+1) 5 := by
    rw [count]
    exact (mass1 s _).trans (by rw [z1,Nat.add_zero])
  have f : count d (n+1) 3 + step 2 (count d (n+1)) 3 s = count d (n+2) 2 :=
    (mass2 s _).symm
  obtain ⟨aa,ab,ac,ae,bc,cb⟩ := small_error (count d (n+3) 0) (count d (n+2) 2)
    (count d (n+1) 3) (count d (n+1) 5) (step 2 (count d (n+1)) 3 s) (by rw [u,v];omega) f
    (left_minor q) (right_minor q)
  have z2 : 2 ∉ s := by
    intro m
    have l := cheap cost (by decide : 2 < 8) m [1] (by simp) (start2 (s:=s))
    exact Nat.not_lt_of_ge ae (expense _ _ _ pos aa l)
  have subs3 : 3 ∈ s → 5 ∈ s := by
    intro m
    have l := cheap cost (by decide : 3 < 8) m [0,1] (by simp) (start12 (s:=s))
    have pay := expense _ _ (step 3 (count d n) 3 s) pos ab l
    have r : step 5 (count d n) 3 s ≠ 0 := by
      have g : count d (n+1) 3 = count d n 7 + step 3 (count d n) 3 s := mass3 s _
      have h : count d (n+1) 5 = count d n 7 + step 5 (count d n) 3 s := mass5 s _
      omega
    apply Classical.byContradiction
    intro no
    apply r
    apply step_zero
    intro c hc he
    have := step_small he
    have v := no_four_six t hc
    have k : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 5 := by omega
    have m : c ≠ 2 := fun w => by rw [w] at he; contradiction
    have o : c ≠ 3 := fun w => by rw [w] at he; contradiction
    grind
  have subs5 : 5 ∈ s → 3 ∈ s := by
    intro m
    have l := cheap cost (by decide : 5 < 8) m [0,2] (by simp) (start13 (s:=s))
    have pay := expense _ _ (step 5 (count d n) 3 s) pos ac l
    have r : step 3 (count d n) 3 s ≠ 0 := by
      have g : count d (n+1) 3 = count d n 7 + step 3 (count d n) 3 s := mass3 s _
      have h : count d (n+1) 5 = count d n 7 + step 5 (count d n) 3 s := mass5 s _
      omega
    apply Classical.byContradiction
    intro no
    apply r
    apply step_zero
    intro c hc he
    have := step_small he
    have k : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    grind
  rcases extra_code t (after_three cross) a b z2 with m|m
  · exact ⟨z2,m,subs3 m⟩
  · exact ⟨z2,subs5 m,m⟩
theorem contradiction (yes : Insert.Census.Exhaustion)
    {d : Word} (t : Topological d) (long : 13 ≤ d.length)
    (a : Crosses d 1) (b : Crosses d 3) (q : Rare d) (e : Early d) (u : Estimates d) :
    False := yes t long a (unique t b q e) u
end Gap
end

section
namespace Insert.Census
open Cover Tercio
abbrev Payload := Request × Weights
inductive Tree where
  | reserve
  | leaf (n : Node) (rows : List Payload)
  | split (cs : List Tree)
namespace Tree
def bare : Nat → Tree → Cover.Plan
  | 0, _ => .reserve
  | _+1, .reserve => .reserve
  | _+1, .leaf n rows => .leaf n (rows.map Prod.fst)
  | h+1, .split cs => .split (cs.map (bare h))
def checked (fuel : Nat) : Nat → Tree → Bool
  | 0, _ => false
  | _+1, .reserve => true
  | _+1, .leaf n rows => rows.all (fun a => (Scene.mk n.d a.1).test fuel a.2)
  | h+1, .split cs => cs.all (checked fuel h)
theorem found {p : Tree} {h fuel : Nat} {n : Node} {r : Request}
    (b : checked fuel h p = true) (m : Found n r (bare h p)) :
    ∃ w, (Scene.mk n.d r).test fuel w = true := by
  induction h generalizing p with
  | zero => contradiction
  | succ h ih =>
    cases p with
    | reserve =>
      rw [bare] at m
      cases m
    | leaf v rs =>
      rw [bare] at m
      cases m with
      | here a =>
        obtain ⟨⟨j,w⟩,q,e⟩ := List.mem_map.mp a
        change j = r at e
        subst j
        rw [checked,List.all_eq_true] at b
        have proof := b (r,w) q
        exact ⟨w,proof⟩
    | split cs =>
      rw [bare] at m
      cases m with
      | child a k =>
        obtain ⟨c,q,rfl⟩ := List.mem_map.mp a
        rw [checked,List.all_eq_true] at b
        exact ih (p:=c) (b c q) k
def test (p : Tree) (fuel h : Nat) (k : Kind) : Bool :=
  Cover.verify h k (root k) (p.bare h) && p.checked fuel h
theorem passed {p : Tree} {fuel h : Nat} {k : Kind} (a : p.test fuel h k = true) :
    Covers h k (p.bare h) ∧ p.checked fuel h = true := by
  rw [test,Bool.and_eq_true] at a
  exact ⟨root_sound a.1,a.2⟩
theorem impossible {p : Tree} {h fuel : Nat} {d : Word} {k : Kind}
    (t : Topological d) (u : Estimates d) (b : checked fuel h p = true)
    (e : Applies k (bare h p) d) : False := by
  obtain ⟨n,r,us,f,eq,nonempty,_,fits⟩ := e
  obtain ⟨w,rw⟩ := found b f
  exact (Scene.mk n.d r).exclude t ⟨us,eq,nonempty,fits⟩ u rw
end Tree
structure Forest where
  minima : Tree
  one : Tree
  many : Tree
namespace Forest
def accepts (F : Forest) (fuel : Nat) : Bool :=
  F.minima.test fuel 12 .minima &&
  F.one.test fuel 10 .one &&
  F.many.test fuel 10 .many
theorem exclude {F : Forest} {fuel : Nat} (yes : F.accepts fuel = true)
    {d : Word} (t : Topological d) (long : 13 ≤ d.length)
    (a : Crosses d 1) (special : UniqueChild d) (u : Estimates d) : False := by
  simp only [accepts,Bool.and_eq_true] at yes
  obtain ⟨m,ma⟩ := Tree.passed yes.1.1
  obtain ⟨o,oa⟩ := Tree.passed yes.1.2
  obtain ⟨v,va⟩ := Tree.passed yes.2
  rcases combine m o v _ t (after_one t a) long special with x|x|x
  · exact Tree.impossible t u ma x
  · exact Tree.impossible t u oa x
  · exact Tree.impossible t u va x
end Forest
end Insert.Census
end

section
namespace Insert
open Cover
open Tercio
def addName (n p x : Nat) : Nat := if x < n then put p x else p
theorem addName_bit {n i : Nat} (h : i < n) (p x : Nat) :
    (addName n p x).testBit i = (p.testBit i || decide (x = i)) := by
  by_cases e : x < n
  · rw [addName,if_pos e,put_bit]
  · simp [addName,e,show x ≠ i by omega]
def lag (p i : Nat) (w : Word) : Int :=
  if p.testBit i then 0 else
    if i ∈ w then (w.idxOf i : Int) + 1 else (w.length : Int)
def inv (p i j : Nat) (w : Word) : Int :=
  if p.testBit i = false ∧ p.testBit j = false ∧ vote i j w = true then 1 else 0
def pos (w : Word) (i : Nat) : Int := (w.idxOf i : Int) + 1
def inversion (w : Word) (i j : Nat) : Int := if vote i j w then 1 else 0
theorem lag_cons {n i : Nat} (h : i < n) (p x : Nat) (w : Word) :
    lag p i (x::w) = (if p.testBit i then 0 else 1) + lag (addName n p x) i w := by
  rw [lag,lag,addName_bit h]
  cases a : p.testBit i
  · by_cases e : x = i
    · simp [e]
    · simp only [List.mem_cons, idxOf_cons_eq, e, Ne.symm e, false_or,
        List.length_cons, Bool.false_eq_true, ite_false, decide_false, Bool.or_false,
        Int.natCast_succ]
      split <;> omega
  · simp
theorem inv_cons {n i j : Nat} (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (p x : Nat) (w : Word) :
    inv p i j (x::w) =
      (if x = j ∧ p.testBit i = false ∧ p.testBit j = false then 1 else 0) +
      inv (addName n p x) i j w := by
  rw [inv,inv,addName_bit hi,addName_bit hj]
  by_cases u : x = i
  · subst x
    simp [vote,ne]
  by_cases v : x = j
  · subst x
    simp [vote,List.idxOf_cons,Ne.symm ne]
  simp [vote,List.idxOf_cons,u,v]
theorem lag_shift {d w : Word} (h : w ∈ orders d) (i : Nat) (a : i < d.length) :
    lag 1 (i+1) (w.map Nat.succ) = pos w i := by
  have v := shift_pos w i
  rw [shift,List.idxOf_cons] at v
  have m : i+1 ∈ w.map Nat.succ := List.mem_map.mpr ⟨i,every_index h a,rfl⟩
  have off : Nat.testBit 1 (i+1) = false := by rw [Nat.testBit_succ]; simp
  simp [lag,off,m,pos]
  simpa using v
theorem inv_shift (w : Word) (i j : Nat) :
    inv 1 (i+1) (j+1) (w.map Nat.succ) = inversion w i j := by
  have v := shift_vote w i j
  rw [vote,shift,List.idxOf_cons,List.idxOf_cons] at v
  have q : vote (i+1) (j+1) (w.map Nat.succ) = vote i j w := by
    simpa [vote] using v
  simp [inv,inversion,q,Nat.testBit_succ]
end Insert
end

section
namespace Insert.Census
open Cover Tercio
def visits (n : Nat) : Nat → Word → List Nat
  | _, [] => []
  | p, i::is => p :: visits n (addName n p i) is
def initialMask (n : Nat) (w : Word) : Nat :=
  carry 0 (w.takeWhile (fun i => decide (i < n)))
def finish (n c : Nat) (w : Word) : Int :=
  total (visits n 0 w) (fun p => Scene.missing p c)
def arrival (n : Nat) (js w : Word) : Int :=
  total (visits n 0 w) (fun p => if js.any (fun j => p.testBit j) then 0 else 1)
theorem fees_at (F : Tariff) (n p i : Nat) (w : Word) :
    F.fees n p (i::w) = F.rate p + (if i < n then F.edge p i else 0) +
      F.fees n (addName n p i) w := by
  by_cases b : i < n <;> simp [Tariff.fees,addName,b]
theorem fees_zero {F : Tariff} (z : ∀ p i, F.edge p i = 0) (n p : Nat) (w : Word) :
    F.fees n p w = total (visits n p w) F.rate := by
  induction w generalizing p with
  | nil => rfl
  | cons i l ih => simp [fees_at,z,visits,total,ih]
theorem base_bill (c : Int) (r : Nat → Int) (n : Nat) (w : Word) :
    (Tariff.base c r).bill n w = c + total (visits n 0 w) r := by
  rw [Tariff.bill,fees_zero (fun _ _ => rfl)]
  simp [Tariff.base]
theorem lag_time {n i : Nat} (a : i < n) (p : Nat) (w : Word) :
    total (visits n p w) (fun h => Scene.lag h i) = Insert.lag p i w := by
  induction w generalizing p with
  | nil => simp [visits,total,Insert.lag]
  | cons k w ih =>
    rw [visits,total,ih,lag_cons a];rfl
theorem at_pos {d w : Word} {n i : Nat} (u : w ∈ orders d) (len : n ≤ d.length)
    (a : i < n) : total (visits n 0 w) (fun h => Scene.lag h i) = pos w i := by
  rw [lag_time a]
  simp [Insert.lag,pos,every_index u (Nat.lt_of_lt_of_le a len)]
theorem vote_steps {n i j : Nat} (a : i < j) (b : j < n) (p : Nat) (w : Word)
    (nd : w.Nodup) (left : j ∈ w → p.testBit j = false) :
    (Scene.voteFee i j).fees n p w = inv p i j w := by
  induction w generalizing p with
  | nil => simp [Tariff.fees,inv,vote]
  | cons k w ih =>
    obtain ⟨nm,dist⟩ := List.nodup_cons.mp nd
    have low (q : j ∈ w) : (addName n p k).testBit j = false := by
      have ne : k ≠ j := by rintro rfl;exact nm q
      simp [addName_bit b,left (by simp [q]),ne]
    rw [fees_at,ih _ dist low,inv_cons (Nat.lt_trans a b) b (Nat.ne_of_lt a)]
    by_cases q : k = j
    · subst k
      have off := left (by simp)
      simp [Scene.voteFee,b,off]
    · simp [Scene.voteFee,q]
theorem vote_bill {n i j : Nat} (a : i < j) (b : j < n) {w : Word} (nd : w.Nodup) :
    (Scene.voteFee i j).bill n w = inversion w i j := by
  rw [Tariff.bill,vote_steps a b 0 w nd (fun _ => Nat.zero_testBit j)]
  simp [Scene.voteFee,inv,inversion]
theorem total_sub {α : Type} (s : List α) (f g : α → Int) :
    total s (fun j => f j - g j) = total s f - total s g := by
  induction s with
  | nil => rfl
  | cons i l ih => simp only [total,ih];omega
namespace Scene
variable (s : Scene)
def waitTime (i : Nat) (w : Word) : Int :=
  pos w i - finish s.codes.length (s.earlier i) w
def value (w : Word) : Atom → Int
  | .height i => 30000*pos w i - s.heightCap i
  | .vote i j => 90000*inversion w i j - 30000
  | .successor i => 30000*(pos w i + s.waitTime i w - arrival s.codes.length (s.after i) w)
  | .gap i j => 30000*(pos w i - pos w j) + spacing (j-i)
  | .nested i j => 30000*(pos w i - pos w j) + 10000 +
      7500*(pos w i - finish s.codes.length (s.earlier j) w + (s.between i j:Int))
  | .both i j => 30000*(pos w i - pos w j) + 11610 + 2205*(s.waitTime i w + s.waitTime j w)
  | .wait i j k => 30000*(pos w i - pos w j) + 13590 + 2814*s.waitTime k w
  | .slope i j => 30000*(pos w i - pos w j) + 70000 - 150000*inversion w i j
  | .late c j => 30000*pos w (j-1) - 8059*finish s.codes.length c w -
      s.correction c j (initialMask s.codes.length w) - offset j
end Scene
end Insert.Census
end

section
namespace Insert.Census.Scene
open Cover Tercio
variable {s : Scene} {d w : Word}
theorem long_enough (h : s.fits d) : s.codes.length ≤ (s.ambient d).length := by
  obtain ⟨us,rfl,_,_⟩ := h
  cases b : s.aug <;> simp [codes,ambient,b]
theorem charge_late (s : Scene) (c j : Nat) (w : Word) :
    (s.rateRow (.late c j)).bill s.codes.length w =
     -offset j + total (visits s.codes.length 0 w)
       (fun p => 30000*lag p (j-1) - 8059*missing p c) -
        s.correction c j (initialMask s.codes.length w) := by
  rw [Tariff.bill,fees_zero (fun _ _ => rfl)]
  rfl
theorem signal (h : s.fits d) (m : w ∈ orders (s.ambient d))
    {a : Atom} (ok : s.available a = true) :
    (s.rateRow a).bill s.codes.length w = s.value w a := by
  have rank := fun {i} (b : i < s.codes.length) => at_pos m (long_enough h) b
  have nd := (mem_words.mp m).2.1
  have delta (i j : Nat) (hi : i < s.codes.length) (hj : j < s.codes.length) :
      total (visits s.codes.length 0 w) (diff i j) = 30000*(pos w i-pos w j) := by
    unfold diff
    rw [total_mul,total_sub,rank hi,rank hj]
  have wait (i : Nat) (b : i < s.codes.length) :
      total (visits s.codes.length 0 w) (fun p => s.waiting p i) = s.waitTime i w := by
    unfold waiting waitTime finish
    rw [total_sub,rank b]
  cases a with
  | height i =>
    simp only [available,eligible,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,total_mul,rank ok.2,value];omega
  | vote i j =>
    simp only [available,parallel,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    have r := vote_bill (show i < j by omega) (show j < s.codes.length by omega) nd
    rw [rateRow,Tariff.join_bill,Tariff.mul_bill,r,base_bill,
      total_zero _ (fun _ => rfl),value]
    omega
  | successor i =>
    simp only [available,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,total_mul,total_sub,total_add,rank ok.1.2,wait i ok.1.2,value]
    simp only [arrival,Int.zero_add]
  | gap i j =>
    simp only [available,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,delta i j (by omega) (by omega),value];omega
  | nested i j =>
    simp only [available,parallel,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,total_add,delta i j (by omega) (by omega),
        total_mul,total_sub,rank (by omega),value,finish]
    omega
  | both i j =>
    simp only [available,parallel,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,total_add,delta i j (by omega) (by omega),
        total_mul,total_add,wait i (by omega),wait j (by omega),value]
    omega
  | wait i j k =>
    simp only [available,parallel,pair,eligible,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,total_add,delta i j (by omega) (by omega),
        total_mul,wait k (by omega),value]
    omega
  | slope i j =>
    simp only [available,parallel,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    have r := vote_bill (show i < j by omega) (show j < s.codes.length by omega) nd
    rw [rateRow,Tariff.join_bill,Tariff.mul_bill,r,base_bill,
        delta i j (by omega) (by omega),value]
    omega
  | late c j =>
    simp only [available,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [charge_late,total_sub,total_mul,total_mul,rank (by omega),value,finish]
    omega
end Insert.Census.Scene
end

section
namespace Insert.Census
open Tercio Cover
variable {α β : Type}
theorem total_group (l : List α) (p : α → Bool) (f : α → Int) :
    total l f = total (l.filter p) f + total (l.filter (fun x => !p x)) f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases b : p i <;> simp only [List.filter_cons,b,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,total,ih] <;> omega
def partAt [DecidableEq β] (l : List α) (key : α → β) (x : α) : List α :=
  l.filter (fun y => decide (key y = key x))
theorem by_groups [DecidableEq β] (l : List α) (key : α → β) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ total (partAt l key x) f) : 0 ≤ total l f := by
  suffices v : ∀ n : Nat, ∀ s : List α, s.length < n →
      (∀ x ∈ s, 0 ≤ total (partAt s key x) f) → 0 ≤ total s f from
    v _ l (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intro s len;omega
  | succ n ih =>
    intro s len g
    cases s with
    | nil => exact Int.le_refl _
    | cons i s =>
      let keep := fun x => decide (key x = key i)
      let other := (i::s).filter (fun x => !keep x)
      rw [total_group _ keep]
      refine Int.add_nonneg (g i (by simp)) (ih other ?_ ?_)
      · have u := List.length_filter_le (fun x => !keep x) s
        have a : other.length ≤ s.length := by simpa [other,keep] using u
        rw [List.length_cons] at len
        omega
      · intro x hx
        have ok := List.mem_filter.mp hx
        have ne : key x ≠ key i := by simpa [keep] using ok.2
        have eq : partAt other key x = partAt (i::s) key x := by
          unfold partAt other
          rw [List.filter_filter]
          apply List.filter_congr
          intro y _
          by_cases b : key y = key x <;> simp [keep,b,ne]
        rw [eq]
        exact g x ok.1
theorem hits (l : List α) (p : α → Bool) (k : Int) :
    total l (fun x => if p x then k else 0) = k * (l.countP p : Int) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [total,List.countP_cons,ih]
    cases p a <;> simp [Int.mul_add,Int.add_comm]
theorem total_const (l : List α) (k : Int) :
    total l (fun _ => k) = k*(l.length:Int) := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [total,ih,List.length_cons,Int.natCast_succ,Int.mul_add];grind
def front (n : Nat) (w : Word) : Word := w.takeWhile (fun i => decide (i < n))
def rest (n : Nat) (w : Word) : Word := w.dropWhile (fun i => decide (i < n))
def ticket (n : Nat) (w : Word) : Nat × Word := (initialMask n w,rest n w)
theorem split_front (n : Nat) (w : Word) : front n w ++ rest n w = w :=
  List.takeWhile_append_dropWhile
theorem short_front (n : Nat) (w : Word) : Named n (front n w) := by
  induction w with
  | nil => simp [front,Named]
  | cons i w ih =>
    by_cases b : i < n
    · simp [front,Named,b] at ih ⊢
      exact ih
    · simp [front,Named,b]
theorem front_rest (n : Nat) (w : Word) :
    front n (rest n w) = [] ∧ rest n (rest n w) = rest n w := by
  induction w with
  | nil => simp [front,rest]
  | cons i w ih =>
    by_cases b : i < n
    · simp [front,rest,b] at ih ⊢
      exact ih
    · simp [front,rest,b]
theorem attach {n : Nat} {u : Word} (a : Named n u) (w : Word) :
    front n (u ++ rest n w) = u ∧ rest n (u ++ rest n w) = rest n w := by
  induction u with
  | nil => exact front_rest _ _
  | cons i u ih =>
    have b := a i (by simp)
    have h := ih (fun j hj => a j (by simp [hj]))
    simp [front,rest,b] at h ⊢
    exact h
variable {d w : Word} {n : Nat}
theorem pieces_of (a : w ∈ orders d) (n : Nat) :
    front n w ∈ blocks d n 0 (initialMask n w) ∧ WordOK d (initialMask n w) (rest n w) := by
  have t := (mem_words.mp a).2
  rw [← split_front n w,word_append] at t
  exact ⟨mem_blocks.mpr ⟨short_front _ _,t.1,rfl⟩,t.2⟩
theorem initial_perm {p : Nat} {u v : Word} (a : u ∈ blocks d n 0 p)
    (b : v ∈ blocks d n 0 p) : u.Perm v := by
  have x := mem_blocks.mp a
  have y := mem_blocks.mp b
  apply same x.2.1.1 y.2.1.1
  intro i
  have h := congrArg (fun r : Nat => r.testBit i) (x.2.2.trans y.2.2.symm)
  have f := Bool.eq_iff_iff.mp h
  simpa [bit_carry] using f
theorem exchange (a : w ∈ orders d) (n : Nat) {u : Word}
    (b : u ∈ blocks d n 0 (initialMask n w)) :
    u ++ rest n w ∈ orders d ∧ ticket n (u ++ rest n w) = ticket n w := by
  have x := mem_blocks.mp b
  have split := pieces_of a n
  have ids := attach x.1 w
  refine ⟨mem_words.mpr ⟨?_,?_⟩,?_⟩
  · rw [List.length_append,(initial_perm b split.1).length_eq,← List.length_append,split_front]
    exact (mem_words.mp a).1
  · rw [word_append,x.2.2]
    exact ⟨x.2.1,split.2⟩
  · change (carry 0 (front _ _),rest _ _) = _
    rw [ids.1,ids.2,x.2.2]
    rfl
theorem grouped (a : w ∈ orders d) (n : Nat) :
    (partAt (orders d) (ticket n) w).Perm
      ((blocks d n 0 (initialMask n w)).map (fun u => u ++ rest n w)) := by
  apply same ((nodup_orders d).sublist List.filter_sublist)
    (map_unique (nodup_blocks _ _ _ _) (fun _ _ _ _ h => List.append_cancel_right h))
  intro v
  rw [List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y⟩
    have equal := Prod.mk.inj (show (initialMask n v,rest n v) = (initialMask n w,rest n w) from y)
    refine ⟨front n v,by rw [← equal.1];exact (pieces_of x n).1,?_⟩
    rw [← equal.2,split_front]
  · rintro ⟨u,b,rfl⟩
    exact exchange a n b
end Insert.Census
end

section
namespace Insert.Census
open Cover Tercio
def failBlock (n c : Nat) (u : Word) : Bool :=
  !sub c (carry 0 (u.takeWhile (fun i => i != n-1)))
theorem omit_last {n p c : Nat} {d u : Word} (b : u ∈ blocks d n 0 p)
    (low : sub c p = true) (absent : p.testBit (n-1) = false) :
    failBlock n c u = false := by
  have e := (mem_blocks.mp b).2.2
  have miss : n-1 ∉ u := by
    intro m
    have r := (bit_carry 0 u (n-1)).mpr (.inr m)
    rw [e,absent] at r
    contradiction
  have skip : ∀ l : Word, n-1 ∉ l → l.takeWhile (fun i => i != n-1) = l := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      simp only [List.mem_cons,not_or] at h
      rw [List.takeWhile_cons_of_pos (p:=fun i => i != n-1) (a:=x) (bne_iff_ne.mpr (Ne.symm h.1)),ih h.2]
  unfold failBlock
  rw [skip u miss,e,low]
  rfl
theorem ceiling_product (a : Int) (n : Nat) (h : 0 < n) :
    a ≤ Scene.ceiling a n * (n:Int) := by
  have z := Int.ediv_mul_le (-a) (show (n:Int) ≠ 0 by omega)
  rw [Scene.ceiling,Int.neg_mul]
  omega
namespace Scene
variable (s : Scene)
def penalty (c j : Nat) (u : Word) : Int :=
  if failBlock s.codes.length c u then s.multiplicity c j else 0
def surplus (c j : Nat) (w : Word) : Int :=
  s.correction c j (initialMask s.codes.length w) -
    s.penalty c j (front s.codes.length w)
theorem block_due (c j p : Nat) (u : Word)
    (b : u ∈ blocks s.codes s.codes.length 0 p) :
    0 ≤ total (blocks s.codes s.codes.length 0 p)
      (fun a => s.correction c j p - s.penalty c j a) := by
  have pos : 0 ≤ s.multiplicity c j := by simp only [multiplicity];split <;> omega
  by_cases z : s.multiplicity c j = 0
  · apply total_nonneg
    intro i
    simp [correction,penalty,z]
  cases e : sub c p with
  | false =>
    apply total_nonneg
    intro i
    simp [correction,penalty,z,e]
    split <;> omega
  | true =>
    cases t : p.testBit (s.codes.length-1) with
    | false =>
      let xs := blocks s.codes s.codes.length 0 p
      have q := total_le (l:=xs) (f:=fun _ => 0)
          (g:=fun a => s.correction c j p - s.penalty c j a)
          (fun i hi => by simp [correction,penalty,z,e,t,omit_last hi e t])
      rw [total_zero _ (fun _ => rfl)] at q
      exact q
    | true =>
      simp only [correction,z,e,t,Bool.not_true,Bool.false_eq_true,ite_false]
      rw [total_sub,total_const]
      unfold penalty
      rw [hits]
      have h := List.length_pos_iff.mpr (List.ne_nil_of_mem b)
      exact Int.sub_nonneg_of_le (ceiling_product _ _ h)
variable {d w : Word}
theorem surplus_group (h : d.take s.codes.length = s.codes) (a : w ∈ orders d) (c j : Nat) :
    0 ≤ total (partAt (orders d) (ticket s.codes.length) w) (s.surplus c j) := by
  let n := s.codes.length
  let p := initialMask n w
  have e : blocks d n 0 p = blocks s.codes n 0 p := by
    change blocks d s.codes.length 0 p = blocks s.codes s.codes.length 0 p
    simp only [blocks,h,List.take_length]
  have z := (pieces_of a n).1
  change front n w ∈ blocks d n 0 p at z
  have b := s.block_due c j _ _ (e ▸ z)
  rw [← e] at b
  rw [← mass_map,mass_perm ((grouped a n).map _),List.map_map,mass_map]
  apply Int.le_trans b
  apply total_le
  intro u m
  have g := (attach (mem_blocks.mp m).1 w).1
  have k := (mem_blocks.mp m).2.2
  change s.correction c j p - s.penalty c j u ≤
    s.correction c j (carry 0 (front n (u ++ rest n w))) -
    s.penalty c j (front n (u ++ rest n w))
  rw [g,k]
theorem surplus_all (h : d.take s.codes.length = s.codes) (c j : Nat) :
    0 ≤ total (orders d) (s.surplus c j) :=
  by_groups _ (ticket s.codes.length) _ (fun _ m => s.surplus_group h m c j)
end Scene
end Insert.Census
end

section
namespace Insert.Census
open Cover Tercio Gap
namespace Scene
variable (s : Scene)
def ordinary (w : Word) (a : Atom) : Int :=
  match a with
  | .late c j => 30000*pos w (j-1) - 8059*finish s.codes.length c w -
      s.penalty c j (front s.codes.length w) - offset j
  | k => s.value w k
def bound (d : Word) (a : Atom) : Prop :=
  s.available a = true →
    10000 * total (orders (s.ambient d)) (fun w => s.ordinary w a) ≤
      (3 * s.error a) * ((orders (s.ambient d)).length : Int)
variable {s} {d : Word}
theorem votes (q : Rare d) {i j : Nat} (h : i < j) (l : j < d.length) :
    10000 * total (orders d) (fun w => 90000*inversion w i j - 30000) ≤
      9 * ((orders d).length : Int) := by
  have p := q i j h l
  unfold inversion
  rw [total_sub,total_mul,hits,total_const]
  omega
theorem voted (q : Rare d) (h : s.fits d) (i j : Nat) : s.bound d (.vote i j) := by
  intro valid
  have a := long_enough h
  simp only [available,parallel,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at valid
  simp only [ordinary,value,error]
  cases b : s.aug with
  | false =>
    simp only [ambient,b,Bool.false_eq_true,ite_false] at a ⊢
    exact votes q (by omega) (by omega)
  | true =>
    simp only [ambient,b,ite_true,padded_length] at a ⊢
    simp only [extra,b,ite_true] at valid
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    rw [pad_total, ← (pad_orders d).length_eq, List.length_map, Nat.add_comm 1 x, Nat.add_comm 1 y]
    simp only [Function.comp_def,inversion,shift_vote]
    exact votes q (i:=x) (j:=y) (by omega) (by omega)
theorem comparison (s : Scene) {d : Word} (h : s.fits d) {a : Atom}
    (b : s.bound d a) (ok : s.available a = true) :
    10000 * total (orders (s.ambient d)) ((s.rateRow a).bill s.codes.length) ≤
      (3 * s.error a) * ((orders (s.ambient d)).length : Int) := by
  have fit : total (orders (s.ambient d)) ((s.rateRow a).bill s.codes.length) ≤
      total (orders (s.ambient d)) (fun w => s.value w a) :=
    total_le _ (fun w m => Int.le_of_eq (signal h m ok))
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left fit (by decide : (0 : Int) ≤ 10000))
  have u := b ok
  cases a with
  | late c j =>
    have move := s.surplus_all (s.first h) c j
    have eq : (fun w => s.ordinary w (.late c j)) =
        fun w => s.value w (.late c j) + s.surplus c j w := by
      funext w
      simp only [ordinary,value,surplus]
      omega
    rw [eq,total_add] at u
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_add_of_nonneg_right move) (by decide : (0 : Int) ≤ 10000)) u
  | _ => exact u
end Scene
structure RankBounds (d : Word) : Prop where
  height : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i, s.bound d (.height i)
  successor : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i, s.bound d (.successor i)
  gap : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.gap i j)
  nested : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.nested i j)
  both : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.both i j)
  wait : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j k, s.bound d (.wait i j k)
  slope : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.slope i j)
  late : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ c j, s.bound d (.late c j)
theorem RankBounds.suffice {d : Word} (r : RankBounds d) (q : Rare d) : Estimates d := by
  intro s l size f a b
  apply Scene.comparison s f _ b
  cases a with
  | height i => exact r.height _ l size f i
  | vote i j => exact Scene.voted q f i j
  | successor i => exact r.successor _ l size f i
  | gap i j => exact r.gap _ l size f i j
  | nested i j => exact r.nested _ l size f i j
  | both i j => exact r.both _ l size f i j
  | wait i j k => exact r.wait _ l size f i j k
  | slope i j => exact r.slope _ l size f i j
  | late c j => exact r.late _ l size f c j
end Insert.Census
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
structure Strict (r : α → α → Prop) : Prop where
  irrefl : ∀ a, ¬r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
def Top (r : α → α → Prop) (xs : List α) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, r a b → xs.idxOf a < xs.idxOf b
def Ext (r : α → α → Prop) (xs w : List α) : Prop :=
  w.Perm xs ∧ Top r w
structure Uniform (r : α → α → Prop) (xs : List α) (W : List (List α)) : Prop where
  points : xs.Nodup
  unique : W.Nodup
  all : ∀ w, w ∈ W ↔ Ext r xs w
def before (a b : α) (w : List α) := decide (w.idxOf a < w.idxOf b)
def count (W : List (List α)) (a b : α) := W.countP (before a b)
def Low (W : List (List α)) (a b : α) : Prop :=
  3 * count W b a ≤ W.length
def Ordered (r : α → α → Prop) (xs : List α) (W : List (List α)) : Prop :=
  Uniform r xs W ∧ Top r xs ∧ xs.Pairwise (Low W)
variable {r : α → α → Prop} {xs w : List α} {W : List (List α)} {a b : α}
theorem distinct_index (h : a ∈ xs) (l : b ∈ xs) (e : a ≠ b) :
    xs.idxOf a ≠ xs.idxOf b := by
  intro t
  have x := List.getElem_idxOf (List.idxOf_lt_length_of_mem h)
  have y := List.getElem_idxOf (List.idxOf_lt_length_of_mem l)
  simp only [t] at x
  exact e (x.symm.trans y)
theorem at_pair {p : α → α → Prop} (d : xs.Pairwise p) (h : a ∈ xs) (l : b ∈ xs)
    (lt : xs.idxOf a < xs.idxOf b) : p a b := by
  have t := List.pairwise_iff_getElem.mp d _ _
    (List.idxOf_lt_length_of_mem h) (List.idxOf_lt_length_of_mem l) lt
  simpa only [List.getElem_idxOf] using t
theorem top_iff (s : Strict r) (nd : xs.Nodup) :
    Top r xs ↔ xs.Pairwise (fun a b => ¬r b a) := by
  constructor
  · intro t
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt h
    have e := t _ (List.getElem_mem hj) _ (List.getElem_mem hi) h
    rw [nd.idxOf_getElem,nd.idxOf_getElem] at e
    omega
  · intro p a ha b hb u
    have d := distinct_index ha hb (show a ≠ b by intro e; exact s.irrefl b (e ▸ u))
    apply Classical.byContradiction
    intro x
    exact at_pair p hb ha (by omega) u
theorem Uniform.replace (u : Uniform r xs W) {ys : List α} (e : ys.Perm xs) :
    Uniform r ys W := by
  refine ⟨e.nodup_iff.mpr u.points,u.unique,?_⟩
  intro v
  rw [u.all]
  exact ⟨fun h => ⟨h.1.trans e.symm,h.2⟩,fun h => ⟨h.1.trans e,h.2⟩⟩
theorem Uniform.perm (u : Uniform r xs W) {w} (m : w ∈ W) : w.Perm xs :=
  ((u.all _).mp m).1
theorem Uniform.position (u : Uniform r xs W) {w} (m : w ∈ W) : Top r w :=
  ((u.all _).mp m).2
theorem Uniform.sees (u : Uniform r xs W) {w} (m : w ∈ W) (h : a ∈ xs) : a ∈ w :=
  (u.perm m).symm.subset h
theorem Uniform.zero (u : Uniform r xs W) (h : a ∈ xs) (l : b ∈ xs)
    (p : r a b) : count W b a = 0 := by
  have n : ¬0 < count W b a := by
    intro t
    obtain ⟨v,m,e⟩ := List.countP_pos_iff.mp t
    have f := u.position m a (u.sees m h) b (u.sees m l) p
    have g : v.idxOf b < v.idxOf a := of_decide_eq_true e
    omega
  omega
theorem Uniform.flip (u : Uniform r xs W) (h : a ∈ xs) (l : b ∈ xs)
    (ne : a ≠ b) : count W a b + count W b a = W.length := by
  have h' (v) (m : v ∈ W) : v.idxOf a ≠ v.idxOf b :=
    distinct_index (u.sees m h) (u.sees m l) ne
  clear u
  unfold count
  induction W with
  | nil => rfl
  | cons w W ih =>
    have e := h' w (by simp)
    have t := ih (fun v m => h' v (by simp [m]))
    simp only [List.countP_cons,before,decide_eq_true_eq,List.length_cons]
    split <;> split <;> omega
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {xs : List α} {W : List (List α)} {a b c : α}
theorem sorted {p : α → α → Prop} (x : List α)
    (tr : ∀ a ∈ x, ∀ b ∈ x, ∀ c ∈ x, p a b → p b c → p a c)
    (all : ∀ a ∈ x, ∀ b ∈ x, p a b ∨ p b a) :
    ∃ y : List α, y.Perm x ∧ y.Pairwise p := by
  classical
  let le (a b : α) := decide (b ∈ x → a ∈ x ∧ p a b)
  have f : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c
    simp only [le,decide_eq_true_eq]
    intro ab bc z
    obtain ⟨y,h⟩ := bc z
    obtain ⟨w,g⟩ := ab y
    exact ⟨w,tr a w b y c z g h⟩
  have g : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    by_cases h : a ∈ x
    · by_cases k : b ∈ x
      · simpa only [h,k,true_and,true_implies] using all a h b k
      · exact .inl (fun u => False.elim (k u))
    exact .inr (fun u => False.elim (h u))
  have m := List.mergeSort_perm x le
  refine ⟨_,m,List.Pairwise.imp_of_mem ?_ (List.pairwise_mergeSort f g x)⟩
  intro a b _ i q
  exact (of_decide_eq_true q (m.subset i)).2
theorem priority (s : Strict r) (_nd : xs.Nodup) (f : α → Nat)
    (mono : ∀ a b, r a b → f a ≤ f b) :
    ∃ w, Ext r xs w ∧ ∀ x ∈ xs, ∀ y ∈ xs, f x < f y → w.idxOf x < w.idxOf y := by
  classical
  let pre (x : α) := xs.countP (fun t => decide (r t x))
  have inc (x y : α) (mx : x ∈ xs) (lt : r x y) : pre x < pre y := by
    let l := xs.erase x
    have e : xs.Perm (x::l) := List.perm_cons_erase mx
    have h : l.countP (fun t => decide (r t x)) ≤ l.countP (fun t => decide (r t y)) := by
      exact List.countP_mono_left (fun t _ b => decide_eq_true (s.trans (of_decide_eq_true b) lt))
    unfold pre
    rw [e.countP_eq,e.countP_eq (fun t => decide (r t y))]
    simp only [List.countP_cons,decide_eq_true_eq,lt,s.irrefl,ite_false,ite_true]
    omega
  let q (x y : α) := f x < f y ∨ f x = f y ∧ pre x ≤ pre y
  have tr : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, q a b → q b c → q a c := by
    intro a _ b _ c _; unfold q;omega
  have comp : ∀ a ∈ xs, ∀ b ∈ xs, q a b ∨ q b a := by
    intro a _ b _;unfold q;omega
  obtain ⟨w,e,h⟩ := sorted xs tr comp
  have forward (x : α) (u : x ∈ xs) (y : α) (v : y ∈ xs) (z : ¬q y x) :
      w.idxOf x < w.idxOf y := by
    have eq : x ≠ y := by rintro rfl;exact z (.inr ⟨rfl,Nat.le_refl _⟩)
    have ne := distinct_index (e.symm.subset u) (e.symm.subset v) eq
    apply Classical.byContradiction
    intro b
    exact z (at_pair h (e.symm.subset v) (e.symm.subset u) (by omega))
  refine ⟨w,⟨e,?_⟩,?_⟩
  · intro x u y v z
    have k := inc x y (e.subset u) z
    have g := mono _ _ z
    apply forward x (e.subset u) y (e.subset v)
    unfold q;omega
  · intro x u y v z
    apply forward x u y v
    unfold q;omega
theorem exists_ext (s : Strict r) (nd : xs.Nodup) : ∃ w, Ext r xs w := by
  obtain ⟨w,h,_⟩ := priority s nd (fun _ => 0) (by intros;exact Nat.le_refl _)
  exact ⟨w,h⟩
theorem Uniform.pos (u : Uniform r xs W) (s : Strict r) : 0 < W.length := by
  obtain ⟨v,h⟩ := exists_ext s u.points
  exact List.length_pos_of_mem ((u.all _).mpr h)
theorem triple (s : Strict r) (u : Uniform r xs W) (x : a ∈ xs) (y : b ∈ xs) (z : c ∈ xs)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (h : ¬r a b) (l : ¬r b c) (m : ¬r a c) :
    ∃ w ∈ W, w.idxOf c < w.idxOf b ∧ w.idxOf b < w.idxOf a := by
  classical
  let down (a x : α) := x = a ∨ r x a
  let f (t : α) : Nat := if down c t then 0 else if down b t then 1 else 2
  have d {v w t} (e : r v w) (g : down t w) : down t v := by
    rcases g with rfl|b
    · exact .inr e
    · exact .inr (s.trans e b)
  have mono : ∀ v w, r v w → f v ≤ f w := by
    intro v w k
    unfold f
    by_cases i : down c w
    · simp [i,d k i]
    by_cases j : down b w
    · simp [i,j,d k j];split <;> omega
    simp [i,j];repeat first | omega | split
  obtain ⟨v,e,t⟩ := priority s u.points f mono
  exact ⟨v,(u.all v).mpr e,t c z b y (by simp [f,down,bc,l]),
    t b y a x (by simp [f,down,ab,bc,ac,h,l,m])⟩
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {xs : List α} {W : List (List α)} {a b c : α}
theorem union_bound (W : List (List α)) (a b c : α) :
    count W c a + W.countP (fun w => before c b w && before b a w)
      ≤ count W b a + count W c b := by
  unfold count
  induction W with
  | nil => exact Nat.le_refl _
  | cons w W ih =>
    simp only [List.countP_cons,Bool.and_eq_true,before,decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> split <;> omega
theorem Uniform.low_trans (u : Uniform r xs W) (s : Strict r)
    (conn : ∀ a ∈ xs, ∀ b ∈ xs, Low W a b ∨ Low W b a)
    (x : a ∈ xs) (y : b ∈ xs) (z : c ∈ xs)
    (h : Low W a b) (k : Low W b c) : Low W a c := by
  apply Classical.byContradiction
  intro t
  have v := (conn a x c z).resolve_left t
  have ab : a ≠ b := by rintro rfl;exact t k
  have bc : b ≠ c := by rintro rfl;exact t h
  have ac : a ≠ c := by rintro rfl;exact t v
  have p := u.flip x z ac
  have l := union_bound W a b c
  have n := u.pos s
  unfold Low at *
  have ha : ¬r a b := by intro e; have := u.zero x y e;omega
  have hb : ¬r b c := by intro e; have := u.zero y z e;omega
  have hc : ¬r a c := by intro e; have := u.zero x z e;omega
  obtain ⟨w,m,i,j⟩ := triple s u x y z ab bc ac ha hb hc
  have pos : 0 < W.countP (fun v => before c b v && before b a v) :=
    List.countP_pos_iff.mpr ⟨w,m,by simp [before,i,j]⟩
  omega
theorem Uniform.arrange (u : Uniform r xs W) (s : Strict r)
    (conn : ∀ a ∈ xs, ∀ b ∈ xs, Low W a b ∨ Low W b a) :
    ∃ ys : List α, ys.Perm xs ∧ Ordered r ys W := by
  obtain ⟨ys,e,d⟩ := sorted (p := Low W) xs (fun _ x _ y _ z => u.low_trans s conn x y z) conn
  refine ⟨ys,e,u.replace e,?_,d⟩
  apply (top_iff s (e.nodup_iff.mpr u.points)).mpr
  apply List.Pairwise.imp_of_mem _ d
  intro a b x y k j
  have neq : b ≠ a := by rintro rfl;exact s.irrefl _ j
  have f := u.flip (e.subset y) (e.subset x) neq
  have z := u.zero (e.subset y) (e.subset x) j
  have h := u.pos s
  unfold Low at k
  omega
def Balanced (strict : Bool) (xs : List α) (W : List (List α)) : Prop :=
  ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧
    W.length + strict.toNat ≤ 3 * count W a b ∧
    W.length + strict.toNat ≤ 3 * count W b a
theorem no_pair {strict : Bool} (h : ¬Balanced strict xs W) (x : a ∈ xs) (y : b ∈ xs) :
    Low W a b ∨ Low W b a := by
  by_cases e : a = b
  · subst b
    left
    have z : ¬0 < count W a a := by
      intro p
      obtain ⟨_,_,m⟩ := List.countP_pos_iff.mp p
      simp [before] at m
    unfold Low;omega
  have no : ¬(W.length + strict.toNat ≤ 3 * count W a b ∧
              W.length + strict.toNat ≤ 3 * count W b a) :=
    fun p => h ⟨a,x,b,y,e,p⟩
  unfold Low
  cases strict <;> simp [Bool.toNat] at no <;> omega
end Balance
end

section
namespace Balance
open Cover
variable {α : Type}
variable {r : α → α → Prop} {xs : List α} {d : List Nat}
structure Chart (r : α → α → Prop) (xs : List α) (d : List Nat) : Prop where
  length : d.length = xs.length
  bit : ∀ j (hj : j < d.length) k,
    d[j].testBit k = true ↔ ∃ hk : k < xs.length, r xs[k] (xs[j]'(by omega))
def mask (p : α → Bool) : List α → Nat
  | [] => 0
  | x::l => if p x then 2*mask p l+1 else 2*mask p l
theorem mask_iff (p : α → Bool) (x : List α) (k : Nat) :
    (mask p x).testBit k = true ↔ ∃ hk : k < x.length, p x[k] = true := by
  induction x generalizing k with
  | nil => simp [mask]
  | cons a x ih =>
    cases k with
    | zero =>
      cases f : p a <;> simp [mask,f,Nat.testBit_zero]
    | succ k =>
      have div : mask p (a::x) / 2 = mask p x := by rw [mask];split <;> omega
      rw [Nat.testBit_succ,div,ih]
      simp
theorem chart_exists (r : α → α → Prop) (xs : List α) : ∃ d, Chart r xs d := by
  classical
  refine ⟨xs.map (fun x => mask (fun y => decide (r y x)) xs),by simp,?_⟩
  intro j hj k
  rw [List.getElem_map,mask_iff]
  simp only [decide_eq_true_eq]
theorem Chart.edge (g : Chart r xs d) (i j : Nat) (hi : i < d.length) (hj : j < d.length) :
    d[j].testBit i = true ↔
      r (xs[i]'(by rw [← g.length];exact hi)) (xs[j]'(by rw [← g.length];exact hj)) := by
  rw [g.bit]
  exact ⟨by rintro ⟨_,x⟩;exact x,fun x => ⟨by rw [← g.length];exact hi,x⟩⟩
theorem Chart.good [DecidableEq α] (g : Chart r xs d) (s : Strict r) (nd : xs.Nodup) (t : Top r xs) :
    Topological d := by
  constructor
  · intro j hj
    apply Nat.lt_pow_two_of_testBit
    intro k b
    cases f : d[j].testBit k with
    | false => rfl
    | true =>
      obtain ⟨hk,x⟩ := (g.bit j hj k).mp f
      have u := t _ (List.getElem_mem hk) _ (List.getElem_mem _) x
      rw [nd.idxOf_getElem,nd.idxOf_getElem] at u
      omega
  · intro i hi j hj f k e
    obtain ⟨hk,x⟩ := (g.bit i hi k).mp e
    exact (g.bit j hj k).mpr ⟨hk,s.trans x ((g.edge i j hi hj).mp f)⟩
theorem Chart.lossless (g : Chart r xs d) {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) :
    r xs[i] xs[j] ↔ (d[j]'(by rw [g.length];exact hj)).testBit i = true :=
  (g.edge i j (by rw [g.length];exact hi) _).symm
def Cut (r : α → α → Prop) (p q : List α) : Prop :=
  ∀ a ∈ p, ∀ b ∈ q, r a b
theorem Chart.cross {p q : List α} (g : Chart r (p++q) d)
    (h : ¬Crosses d p.length) : Cut r p q := by
  intro a x b y
  obtain ⟨i,u,rfl⟩ := List.getElem_of_mem x
  obtain ⟨j,v,rfl⟩ := List.getElem_of_mem y
  have lg := g.length
  simp only [List.length_append] at lg
  have hj : p.length+j < d.length := by omega
  have e : d[p.length+j].testBit i = true := by
    cases f : d[p.length+j].testBit i with
    | false => exact False.elim (h ⟨i,_,hj,u,by omega,f⟩)
    | true => rfl
  have t := (g.edge i _ (by omega) hj).mp e
  simpa [List.getElem_append_left u,List.getElem_append_right] using t
end Balance
end

section
namespace Balance
open Cover
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {xs w : List α} {d v : List Nat} {W : List (List α)}
def number (xs w : List α) := w.map (fun x => xs.idxOf x)
theorem number_self (nd : xs.Nodup) : number xs xs = List.range xs.length := by
  apply List.ext_getElem (by simp [number])
  intro i h k
  simp only [number,List.getElem_map,List.getElem_range,nd.idxOf_getElem]
theorem number_pos (m : w ⊆ xs) {x : α} (b : x ∈ xs) :
    (number xs w).idxOf (xs.idxOf x) = w.idxOf x := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    have h := ih (fun {_} k => m (by simp [k]))
    have v : y ∈ xs := m (by simp)
    by_cases q : y = x
    · simp [q,number]
    have a := distinct_index v b q
    simp only [number,List.map_cons,List.idxOf_cons,beq_iff_eq,a,q,ite_false]
    simpa [number,a,q,show (y == x) = false from beq_eq_false_iff_ne.mpr q, show (xs.idxOf y == xs.idxOf x) = false from beq_eq_false_iff_ne.mpr a] using congrArg Nat.succ h
theorem Chart.represents (g : Chart r xs d) (nd : xs.Nodup) (e : w.Perm xs) :
    number xs w ∈ orders d ↔ Top r w := by
  have pm : (number xs w).Perm (List.range d.length) := by
    rw [g.length,← number_self nd]
    exact e.map _
  have at_i (i : Nat) (h : i < xs.length) :
      (number xs w).idxOf i = w.idxOf xs[i] := by
    have q := number_pos e.subset (List.getElem_mem h)
    rwa [nd.idxOf_getElem] at q
  rw [mem_orders,Extension]
  constructor
  · intro l a x b y k
    obtain ⟨i,u,rfl⟩ := List.getElem_of_mem (e.subset x)
    obtain ⟨j,v,rfl⟩ := List.getElem_of_mem (e.subset y)
    rw [← at_i _ u,← at_i _ v]
    exact l.2 _ _ _ ((g.lossless u v).mp k)
  · intro h
    refine ⟨pm,?_⟩
    intro j hj i b
    obtain ⟨hi,q⟩ := (g.bit j hj i).mp b
    have v : j < xs.length := by rw [← g.length];exact hj
    rw [at_i i hi,at_i j v]
    exact h _ (e.symm.subset (List.getElem_mem hi)) _
      (e.symm.subset (List.getElem_mem v)) q
variable [Inhabited α]
def letters (xs : List α) (v : List Nat) := v.map (fun i => xs.getD i default)
omit [DecidableEq α] in
theorem letters_self (xs : List α) : letters xs (List.range xs.length) = xs := by
  apply List.ext_getElem (by simp [letters])
  intro i h k
  simp only [letters,List.getElem_map,List.getElem_range,List.getD,
    List.getElem?_eq_getElem k,Option.getD_some]
theorem number_letters (nd : xs.Nodup) (m : v ⊆ List.range xs.length) :
    number xs (letters xs v) = v := by
  rw [number,letters,List.map_map]
  apply List.ext_getElem (by simp)
  intro i h k
  have b := List.mem_range.mp (m (List.getElem_mem k))
  simp only [List.getElem_map,Function.comp_apply,List.getD,List.getElem?_eq_getElem b,
    Option.getD_some,nd.idxOf_getElem]
theorem letters_number (m : w ⊆ xs) : letters xs (number xs w) = w := by
  rw [letters,number,List.map_map]
  apply List.ext_getElem (by simp)
  intro i h k
  have b := List.idxOf_lt_length_of_mem (m (List.getElem_mem k))
  simp only [List.getElem_map,Function.comp_apply,List.getD,List.getElem?_eq_getElem b,
    Option.getD_some,List.getElem_idxOf]
theorem Chart.enumerate (g : Chart r xs d) (nd : xs.Nodup) :
    Uniform r xs ((orders d).map (letters xs)) := by
  have pm (v) (a : v ∈ orders d) : v.Perm (List.range xs.length) := by
    rw [← g.length];exact (mem_orders.mp a).1
  refine ⟨nd,Insert.map_unique (nodup_orders d) ?_,?_⟩
  · intro a h b k e
    have q := congrArg (number xs) e
    rwa [number_letters nd (pm _ h).subset,number_letters nd (pm _ k).subset] at q
  · intro u
    rw [List.mem_map]
    constructor
    · rintro ⟨v,h,rfl⟩
      have m := pm v h
      have pr : (letters xs v).Perm xs := by
        have j : (letters xs v).Perm (letters xs (List.range xs.length)) := m.map _
        rwa [letters_self] at j
      exact ⟨pr,(g.represents nd pr).mp (by rwa [number_letters nd m.subset])⟩
    · intro a
      exact ⟨number xs u,(g.represents nd a.1).mpr a.2,letters_number a.1.subset⟩
omit [Inhabited α] in
theorem Chart.identify (g : Chart r xs d) (u : Uniform r xs W) :
    (W.map (number xs)).Perm (orders d) := by
  cases xs with
  | nil =>
    have l := g.length
    have p : d = [] := List.length_eq_zero_iff.mp l
    subst d
    have e : W.Perm [[]] := by
      apply Insert.same u.unique (by simp)
      intro w
      rw [u.all]
      simp [Ext,Top]
      rintro rfl; simp
    exact e.map _
  | cons x l =>
    letI : Inhabited α := ⟨x⟩
    have v := g.enumerate u.points
    have f := Insert.same u.unique v.unique (fun w => (u.all w).trans (v.all w).symm)
    have h := f.map (number (x::l))
    rw [List.map_map] at h
    have q : List.map (number (x::l) ∘ letters (x::l)) (orders d) = (orders d).map id := by
      apply List.map_congr_left
      intro w o
      apply number_letters u.points
      rw [← g.length]
      exact (mem_orders.mp o).1.subset
    rwa [q,List.map_id] at h
omit [Inhabited α] in
theorem Chart.mass (g : Chart r xs d) (u : Uniform r xs W) :
    (orders d).length = W.length := by
  simpa only [List.length_map] using (g.identify u).length_eq.symm
omit [Inhabited α] in
theorem Chart.votes (g : Chart r xs d) (u : Uniform r xs W)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    (orders d).countP (vote i j) = count W xs[j] xs[i] := by
  rw [← (g.identify u).countP_eq,List.countP_map]
  apply List.countP_congr
  intro w m
  have a := number_pos (u.perm m).subset (List.getElem_mem hi)
  have b := number_pos (u.perm m).subset (List.getElem_mem hj)
  rw [u.points.idxOf_getElem] at a b
  simp only [Function.comp_apply,vote,before,a,b]
omit [Inhabited α] in
theorem Chart.third (g : Chart r xs d) (u : Uniform r xs W) :
    xs.Pairwise (Low W) ↔ Third d := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro p i j lt e
    rw [g.length] at e
    have a := Nat.lt_trans lt e
    rw [g.mass u,g.votes u a e]
    exact p i j a e lt
  · intro p i j a b lt
    have j' : j < d.length := by rw [g.length];exact b
    have f := p i j lt j'
    rwa [g.mass u,g.votes u a b] at f
end Balance
end

section
namespace Balance
open Cover
variable {d w : List Nat} {i j : Nat}
def crown (d : List Nat) := d ++ [2^d.length-1]
@[simp] theorem crown_length (d : List Nat) : (crown d).length = d.length+1 := by
  simp [crown]
theorem crown_old (d : List Nat) (i : Nat) (h : i < d.length) :
    (crown d)[i]'(by simp;omega) = d[i] := List.getElem_append_left h
theorem crown_new (d : List Nat) :
    (crown d)[d.length]'(by simp) = 2^d.length-1 := by
  simp [crown,List.getElem_append_right]
theorem goes_back (t : Topological d) {i j} {h : j < d.length}
    (b : d[j].testBit i = true) : i < j := by
  apply Classical.byContradiction
  intro o
  have a := Nat.lt_of_lt_of_le (t.earlier j h) (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : j ≤ i))
  have f := Nat.testBit_lt_two_pow a
  exact Bool.noConfusion (f.symm.trans b)
theorem crown_good (t : Topological d) : Topological (crown d) := by
  have z := crown_length d
  constructor
  · intro j hj
    by_cases h : j < d.length
    · rw [crown_old d j h]
      exact t.earlier _ _
    have e : j = d.length := by omega
    subst j
    rw [crown_new]
    have := Nat.two_pow_pos d.length
    omega
  · intro i hi j hj f k b
    by_cases h : j < d.length
    · rw [crown_old d j h] at f ⊢
      have a := Nat.lt_trans (goes_back t f) h
      rw [crown_old d i a] at b
      exact t.transitive _ _ _ _ f _ b
    have e : j = d.length := by omega
    subst j
    rw [crown_new,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at f ⊢
    rw [crown_old d i f] at b
    exact Nat.lt_trans (goes_back t b) f
theorem crown_cross (k : Crosses d i) : Crosses (crown d) i := by
  obtain ⟨x,y,h,a,b,c⟩ := k
  exact ⟨x,y,by rw [crown_length];omega,a,b,by rwa [crown_old d y h]⟩
theorem in_range {n} (e : w.Perm (List.range n)) (x : i < n) :
    (w++[n]).idxOf i = w.idxOf i := by
  simp [List.idxOf_append,e.symm.subset (List.mem_range.mpr x)]
theorem above_range {n} (e : w.Perm (List.range n)) : (w++[n]).idxOf n = w.length := by
  have h : n ∉ w := fun m => Nat.lt_irrefl _ (List.mem_range.mp (e.subset m))
  simp [List.idxOf_append,h]
theorem crown_orders_iff (t : Topological d) :
    w++[d.length] ∈ orders (crown d) ↔ w ∈ orders d := by
  have l := crown_length d
  rw [mem_orders,mem_orders,Extension,Extension,congrArg List.range l,List.range_succ,List.perm_append_right_iff]
  constructor
  · rintro ⟨e,l⟩
    refine ⟨e,?_⟩
    intro j hj i b
    have v := l j (by omega) i (by rwa [crown_old d j hj])
    rwa [in_range e (Nat.lt_trans (goes_back t b) hj),in_range e hj] at v
  · rintro ⟨e,l⟩
    refine ⟨e,?_⟩
    intro j hj i b
    by_cases h : j < d.length
    · rw [crown_old d j h] at b
      rw [in_range e (Nat.lt_trans (goes_back t b) h),in_range e h]
      exact l _ _ _ b
    have g : j = d.length := by omega
    subst j
    rw [crown_new,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at b
    rw [in_range e b,above_range e]
    exact List.idxOf_lt_length_of_mem (e.symm.subset (List.mem_range.mpr b))
theorem below_top (a : w ∈ orders (crown d)) (h : i < d.length) :
    w.idxOf i < w.idxOf d.length := by
  exact (mem_orders.mp a).2 _ (by simp : d.length < (crown d).length) i
    (by rw [crown_new,Nat.testBit_two_pow_sub_one];exact decide_eq_true h)
theorem crown_last (a : w ∈ orders (crown d)) : ∃ v, w = v++[d.length] := by
  have e := (mem_orders.mp a).1
  obtain f|⟨v,x,h⟩ := List.eq_nil_or_concat w
  · subst w
    have := e.length_eq
    simp at this
  rw [List.concat_eq_append] at h
  subst w
  have z : x ∉ v := by
    have g := (List.nodup_append.mp (e.nodup_iff.mpr (List.nodup_range)))
    intro u
    exact g.2.2 _ u _ (by simp) rfl
  have y := List.mem_range.mp (e.subset (show x ∈ v++[x] by simp))
  rw [crown_length] at y
  by_cases h : x = d.length
  · exact ⟨v,by rw [h]⟩
  have m : d.length ∈ v := by
    have l := e.symm.subset (List.mem_range.mpr (by simp : d.length < (crown d).length))
    simpa [Ne.symm h] using l
  have f := below_top a (show x < d.length by omega)
  simp only [List.idxOf_append,z,m,ite_true,ite_false,List.idxOf_cons_self,Nat.zero_add] at f
  have := List.idxOf_lt_length_of_mem m
  omega
theorem crown_orders (t : Topological d) :
    (orders (crown d)).Perm ((orders d).map (fun w => w++[d.length])) := by
  refine Insert.same (nodup_orders _) (Insert.map_unique (nodup_orders d) ?_) ?_
  · intro a _ b _ e
    simpa only [List.append_cancel_right_eq] using e
  · intro v
    rw [List.mem_map]
    constructor
    · intro m
      obtain ⟨w,rfl⟩ := crown_last m
      exact ⟨w,(crown_orders_iff t).mp m,rfl⟩
    · rintro ⟨w,m,rfl⟩
      exact (crown_orders_iff t).mpr m
theorem crown_third (t : Topological d) (k : Third d) : Third (crown d) := by
  intro i j a b
  rw [crown_length] at b
  by_cases h : j < d.length
  · have u := crown_orders t
    rw [u.length_eq,u.countP_eq,List.length_map,List.countP_map]
    have g : (orders d).countP (vote i j ∘ (fun w => w++[d.length])) =
        (orders d).countP (vote i j) := by
      apply List.countP_congr
      intro w m
      have f := (mem_orders.mp m).1
      simp only [Function.comp_apply,vote,in_range f h,in_range f (Nat.lt_trans a h)]
    rw [g]
    exact k _ _ a h
  have eq : j = d.length := by omega
  subst j
  have f : (orders (crown d)).countP (vote i d.length) = 0 := by
    apply List.countP_eq_zero.mpr
    intro w m l
    have u := below_top m a
    have v : w.idxOf d.length < w.idxOf i := of_decide_eq_true l
    omega
  simp [f]
end Balance
end

section
namespace Balance
open Cover Insert.Census
def raiseBy : Nat → List Nat → List Nat
  | 0, d => d
  | n+1, d => crown (raiseBy n d)
theorem raiseBy_length (n : Nat) (d : List Nat) : (raiseBy n d).length = d.length+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [raiseBy,crown_length,ih];omega
theorem raiseBy_valid {d : List Nat} (t : Topological d) (q : Third d)
    (n : Nat) : Topological (raiseBy n d) ∧ Third (raiseBy n d) := by
  induction n with
  | zero => exact ⟨t,q⟩
  | succ n ih => exact ⟨crown_good ih.1,crown_third ih.1 ih.2⟩
theorem raiseBy_cross {d : List Nat} {i} (h : Crosses d i) (n : Nat) :
    Crosses (raiseBy n d) i := by
  induction n with
  | zero => exact h
  | succ n ih => exact crown_cross ih
theorem crown_rare (t : Topological d) (k : Gap.Rare d) : Gap.Rare (crown d) := by
  intro i j a b
  rw [crown_length] at b
  by_cases h : j < d.length
  · have u := crown_orders t
    rw [u.length_eq,u.countP_eq,List.length_map,List.countP_map]
    have g : (orders d).countP (vote i j ∘ (fun w => w++[d.length])) =
        (orders d).countP (vote i j) := by
      apply List.countP_congr
      intro w m
      have f := (mem_orders.mp m).1
      simp only [Function.comp_apply,vote,in_range f h,in_range f (Nat.lt_trans a h)]
    rw [g]
    exact k _ _ a h
  have eq : j = d.length := by omega
  subst j
  have f : (orders (crown d)).countP (vote i d.length) = 0 := by
    apply List.countP_eq_zero.mpr
    intro w m l
    have u := below_top m a
    have v : w.idxOf d.length < w.idxOf i := of_decide_eq_true l
    omega
  simp [f]
theorem raise_rare {d : List Nat} (t : Topological d) (q : Gap.Rare d)
    (n : Nat) : Topological (raiseBy n d) ∧ Gap.Rare (raiseBy n d) := by
  induction n with
  | zero => exact ⟨t,q⟩
  | succ n ih => exact ⟨crown_good ih.1,crown_rare ih.1 ih.2⟩
def Estimates : Prop := ∀ d : List Nat, Topological d → Gap.Rare d →
  4 ≤ d.length → Gap.Early (raiseBy 100 d) ∧ RankBounds (raiseBy 100 d)
def ObstructionFree : Prop := ∀ d : List Nat, Topological d → Third d →
  Crosses d 1 → Crosses d 3 → False
def GapFree : Prop := ∀ d : List Nat, Topological d → Gap.Rare d →
  Crosses d 1 → Crosses d 3 → False
theorem no_core (yes : Insert.Census.Exhaustion)
    (p : Estimates) : GapFree := by
  intro d t q a b
  obtain ⟨s,u⟩ := raise_rare t q 100
  have lg : 13 ≤ (raiseBy 100 d).length := by rw [raiseBy_length];omega
  have size : 4 ≤ d.length := by obtain ⟨_,_,u,_,v,_⟩ := b;omega
  obtain ⟨e,z⟩ := p _ t q size
  exact Gap.contradiction yes s lg (raiseBy_cross a 100)
    (raiseBy_cross b 100) u e (z.suffice u)
theorem impossible (yes : Insert.Census.Exhaustion)
    (p : Estimates) : ObstructionFree := by
  intro d t q
  exact no_core yes p d t (fun i j x y => by have := q i j x y;omega)
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {p q w : List α} {U V W : List (List α)}
theorem uniform_exists (r : α → α → Prop) (h : p.Nodup) : ∃ U, Uniform r p U := by
  cases p with
  | nil =>
    refine ⟨[[]],h,by simp,?_⟩
    intro w
    simp [Ext,Top]
    rintro rfl;simp
  | cons a xs =>
    letI : Inhabited α := ⟨a⟩
    obtain ⟨d,f⟩ := chart_exists r (a::xs)
    exact ⟨_,f.enumerate h⟩
omit [DecidableEq α] in
theorem Cut.disjoint (c : Cut r p q) (s : Strict r) {x : α} (b : x ∈ q) :
    x ∉ p := fun a => s.irrefl x (c x a x b)
omit [DecidableEq α] in
theorem Cut.nd (c : Cut r p q) (s : Strict r) (h : p.Nodup) (k : q.Nodup) :
    (p++q).Nodup := by
  rw [List.nodup_append]
  exact ⟨h,k,by intro a x b y eq; exact c.disjoint s y (eq ▸ x)⟩
theorem Cut.join (c : Cut r p q) (s : Strict r)
    {u v} (h : Ext r p u) (k : Ext r q v) (d : p.Nodup) (e : q.Nodup) :
    Ext r (p++q) (u++v) := by
  have pm := h.1.append k.1
  refine ⟨pm,(top_iff s (pm.nodup_iff.mpr (c.nd s d e))).mpr (List.pairwise_append.mpr ?_)⟩
  refine ⟨(top_iff s (h.1.nodup_iff.mpr d)).mp h.2,
    (top_iff s (k.1.nodup_iff.mpr e)).mp k.2,?_⟩
  intro a x b y z
  exact s.irrefl a (s.trans (c a (h.1.subset x) b (k.1.subset y)) z)
omit [DecidableEq α] in
theorem partition_run (f : α → Bool)
    (h : w.Pairwise (fun a b => f b = true → f a = true)) :
    w.filter f ++ w.filter (fun a => !f a) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp h
    cases t : f a with
    | true => simp [t,ih v]
    | false =>
      have e : w.filter f = [] := List.filter_eq_nil_iff.mpr fun b y z => by
        have := u b y z
        exact Bool.noConfusion (t.symm.trans this)
      have g := ih v
      rw [e,List.nil_append] at g
      simp [t,e,g]
theorem Cut.separate (c : Cut r p q) (s : Strict r)
    (d : p.Nodup) (e : q.Nodup) (h : Ext r (p++q) w) :
    ∃ u v, Ext r p u ∧ Ext r q v ∧ u++v=w := by
  let f (x : α) := decide (x ∈ p)
  have a : p.filter f = p := List.filter_eq_self.mpr fun _ m => decide_eq_true m
  have b : q.filter f = [] := List.filter_eq_nil_iff.mpr (fun x m k => c.disjoint s m (of_decide_eq_true k))
  have a' : p.filter (fun x => !f x) = [] :=
    List.filter_eq_nil_iff.mpr fun x m => by simp [f,m]
  have b' : q.filter (fun x => !f x) = q :=
    List.filter_eq_self.mpr fun x m => by simp [f,c.disjoint s m]
  have u := h.1.filter f
  have v := h.1.filter (fun x => !f x)
  rw [List.filter_append,a,b,List.append_nil] at u
  rw [List.filter_append,a',b',List.nil_append] at v
  have pair := (top_iff s (h.1.nodup_iff.mpr (c.nd s d e))).mp h.2
  refine ⟨_,_,⟨u,(top_iff s (u.nodup_iff.mpr d)).mpr (pair.filter _)⟩,
    ⟨v,(top_iff s (v.nodup_iff.mpr e)).mpr (pair.filter _)⟩,partition_run _ ?_⟩
  apply List.Pairwise.imp_of_mem _ pair
  intro x y i _ z m
  rcases List.mem_append.mp (h.1.subset i) with k|k
  · exact decide_eq_true k
  · exact False.elim (z (c y (of_decide_eq_true m) x k))
def concat (U V : List (List α)) :=
  U.flatMap (fun x => V.map (fun y => x++y))
theorem Uniform.concat (u : Uniform r p U) (v : Uniform r q V)
    (s : Strict r) (c : Cut r p q) : Uniform r (p++q) (Balance.concat U V) := by
  refine ⟨c.nd s u.points v.points,?_,?_⟩
  · apply Insert.flat_unique u.unique
    · intro a _
      exact Insert.map_unique v.unique (fun _ _ _ _ h => List.append_inj_right h rfl)
    · intro a x b y z i j
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
      obtain ⟨_,_,m⟩ := List.mem_map.mp j
      exact List.append_inj_left m.symm ((u.perm x).length_eq.trans (u.perm y).length_eq.symm)
  · intro w
    rw [Balance.concat,List.mem_flatMap]
    constructor
    · rintro ⟨a,x,k⟩
      obtain ⟨b,y,rfl⟩ := List.mem_map.mp k
      exact c.join s ((u.all a).mp x) ((v.all b).mp y) u.points v.points
    · intro k
      obtain ⟨a,b,x,y,rfl⟩ := c.separate s u.points v.points k
      exact ⟨a,(u.all _).mpr x,List.mem_map.mpr ⟨b,(v.all _).mpr y,rfl⟩⟩
theorem Uniform.product (w : Uniform r (p++q) W) (u : Uniform r p U) (v : Uniform r q V)
    (s : Strict r) (c : Cut r p q) : W.Perm (Balance.concat U V) := by
  have t := u.concat v s c
  exact Insert.same w.unique t.unique fun x => (w.all x).trans (t.all x).symm
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {p q : List α} {U V W : List (List α)} {a b : α}
omit [DecidableEq α] in
theorem concat_length (U V : List (List α)) :
    (concat U V).length = U.length * V.length := by
  induction U with
  | nil => simp [concat]
  | cons a U ih => simp only [concat,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,Nat.succ_mul,Nat.add_comm] at *;omega
omit [DecidableEq α] in
theorem concat_left (U V : List (List α)) (f : List α → Bool)
    (h : ∀ a ∈ U, ∀ b ∈ V, f (a++b) = f a) :
    (concat U V).countP f = U.countP f * V.length := by
  induction U with
  | nil => simp [concat]
  | cons a U ih =>
    have e : (V.map (fun b => a++b)).countP f = if f a then V.length else 0 := by
      rw [List.countP_map]
      have m : (f ∘ (fun b => a++b)) = (fun b => f (a++b)) := rfl
      have g : (V.countP (fun b => f (a++b))) = V.countP (fun _ => f a) :=
        List.countP_congr (fun b x => by rw [h a (by simp) b x])
      rw [m,g]
      cases y : f a <;> simp
    rw [show concat (a::U) V = V.map (fun b => a++b) ++ concat U V from rfl,
      List.countP_append,List.countP_cons,e,ih (fun _ x => h _ (by simp [x]))]
    cases y : f a <;> simp [Nat.add_mul,Nat.add_comm]
omit [DecidableEq α] in
theorem concat_right (U V : List (List α)) (f : List α → Bool)
    (h : ∀ a ∈ U, ∀ b ∈ V, f (a++b) = f b) :
    (concat U V).countP f = U.length * V.countP f := by
  induction U with
  | nil => simp [concat]
  | cons a U ih =>
    have e : (V.map (fun b => a++b)).countP f = V.countP f := by
      rw [List.countP_map]
      exact List.countP_congr (fun b x => Iff.of_eq (congrArg (· = true) (h a (by simp) b x)))
    rw [show concat (a::U) V = V.map (fun b => a++b) ++ concat U V from rfl,
      List.countP_append,e,ih (fun _ x => h _ (by simp [x])),List.length_cons,Nat.succ_mul,Nat.add_comm]
structure Factor (r : α → α → Prop) (p q : List α)
    (U V W : List (List α)) : Prop where
  s : Strict r
  c : Cut r p q
  u : Uniform r p U
  v : Uniform r q V
  w : Uniform r (p++q) W
namespace Factor
variable (f : Factor r p q U V W)
include f
theorem length : W.length = U.length * V.length :=
  (f.w.product f.u f.v f.s f.c).length_eq.trans (concat_length _ _)
theorem left (x : a ∈ p) (y : b ∈ p) : count W a b = count U a b * V.length := by
  unfold count
  rw [(f.w.product f.u f.v f.s f.c).countP_eq]
  apply concat_left
  intro i h _ _
  simp [before,List.idxOf_append,f.u.sees h x,f.u.sees h y]
theorem right (x : a ∈ q) (y : b ∈ q) : count W a b = U.length * count V a b := by
  unfold count
  rw [(f.w.product f.u f.v f.s f.c).countP_eq]
  apply concat_right
  intro i h _ _
  have mx : a ∉ i := fun m => f.c.disjoint f.s x ((f.u.perm h).subset m)
  have my : b ∉ i := fun m => f.c.disjoint f.s y ((f.u.perm h).subset m)
  simp [before,List.idxOf_append,mx,my]
theorem low_left (x : a ∈ p) (y : b ∈ p) : Low W a b ↔ Low U a b := by
  unfold Low
  rw [f.left y x,f.length,← Nat.mul_assoc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h (f.v.pos f.s),fun h => Nat.mul_le_mul_right _ h⟩
theorem low_right (x : a ∈ q) (y : b ∈ q) : Low W a b ↔ Low V a b := by
  unfold Low
  rw [f.right y x,f.length,Nat.mul_left_comm]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (f.u.pos f.s),fun h => Nat.mul_le_mul_left _ h⟩
theorem split_top (d : Top r (p++q)) : Top r p ∧ Top r q := by
  have t := List.pairwise_append.mp ((top_iff f.s f.w.points).mp d)
  exact ⟨(top_iff f.s f.u.points).mpr t.1,(top_iff f.s f.v.points).mpr t.2.1⟩
theorem split (t : Top r (p++q)) (m : (p++q).Pairwise (Low W)) :
    Ordered r p U ∧ Ordered r q V := by
  have h := f.split_top t
  have k := List.pairwise_append.mp m
  exact ⟨⟨f.u,h.1,List.Pairwise.imp_of_mem (fun x y => (f.low_left x y).mp) k.1⟩,
    ⟨f.v,h.2,List.Pairwise.imp_of_mem (fun x y => (f.low_right x y).mp) k.2.1⟩⟩
theorem combine (g : p.Pairwise (Low U)) (h : q.Pairwise (Low V)) :
    (p++q).Pairwise (Low W) := by
  rw [List.pairwise_append]
  refine ⟨List.Pairwise.imp_of_mem (fun x y => (f.low_left x y).mpr) g,
    List.Pairwise.imp_of_mem (fun x y => (f.low_right x y).mpr) h,?_⟩
  intro a x b y
  have z := f.w.zero (List.mem_append_left q x) (List.mem_append_right p y) (f.c _ x _ y)
  simp [Low,z]
theorem lift_left (e : Balanced false p U) : Balanced false (p++q) W := by
  obtain ⟨a,x,b,y,h,i,j⟩ := e
  refine ⟨a,List.mem_append_left _ x,b,List.mem_append_left _ y,h,?_⟩
  simp only [Bool.toNat_false,Nat.add_zero] at i j ⊢
  rw [f.length,f.left x y,f.left y x,← Nat.mul_assoc,← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ i,Nat.mul_le_mul_right _ j⟩
theorem lift_right (e : Balanced false q V) : Balanced false (p++q) W := by
  obtain ⟨a,x,b,y,h,i,j⟩ := e
  refine ⟨a,List.mem_append_right _ x,b,List.mem_append_right _ y,h,?_⟩
  simp only [Bool.toNat_false,Nat.add_zero] at i j ⊢
  rw [f.length,f.right x y,f.right y x,Nat.mul_left_comm 3 U.length,Nat.mul_left_comm 3 U.length]
  exact ⟨Nat.mul_le_mul_left _ i,Nat.mul_le_mul_left _ j⟩
end Factor
theorem factor (s : Strict r) (c : Cut r p q) (w : Uniform r (p++q) W) :
    ∃ U V, Factor r p q U V W := by
  have a := List.nodup_append.mp w.points
  obtain ⟨U,u⟩ := uniform_exists r a.1
  obtain ⟨V,v⟩ := uniform_exists r a.2.1
  exact ⟨U,V,s,c,u,v,w⟩
end Balance
end

section
namespace Balance
open Cover
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {a b c : α} {W : List (List α)} {d : List Nat}
def Triple (r : α → α → Prop) (a b c : α) : Prop :=
  r a c ∧ ¬r a b ∧ ¬r b a ∧ ¬r b c ∧ ¬r c b
theorem bad2 : ¬ Third [0,0] := by
  intro t
  exact (by decide : ¬(3*(orders [0,0]).countP (vote 0 1) ≤ (orders [0,0]).length))
    (t 0 1 (by decide) (by decide))
theorem bad000 : ¬ Third [0,0,0] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem bad002 : ¬ Third [0,0,2] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem bad003 : ¬ Third [0,0,3] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem bad010 : ¬ Third [0,1,0] := by
  intro t
  have h := t 1 2 (by decide) (by decide)
  revert h;decide
theorem exact001 : Third [0,0,1] := by
  intro i j h b
  change j < 3 at b
  have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by omega
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
theorem pair_good (s : Strict r) (u : Ordered r [a,b] W) : r a b := by
  obtain ⟨d,g⟩ := chart_exists r [a,b]
  have z := g.length
  have h := g.good s u.1.points u.2.1
  have t := (g.third u.1).mp u.2.2
  obtain ⟨i,j,rfl⟩ : ∃ i j, d = [i,j] := by
    match d with
    | [i,j] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp at z
  have x : i < 1 := h.earlier 0 (by simp)
  have y : j < 2 := h.earlier 1 (by simp)
  have e : i = 0 := by omega
  subst i
  have f : j = 0 ∨ j = 1 := by omega
  rcases f with rfl|rfl
  · exact False.elim (bad2 t)
  exact (g.edge 0 1 (by simp) (by simp)).mp (by decide)
omit [DecidableEq α] in
theorem triple_codes (t : Topological d) (l : d.length=3) :
    ∃ i j, d = [0,i,j] ∧ i < 2 ∧ j < 4 := by
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, d = [i,j,k] := by
    match d with
    | [i,j,k] => exact ⟨_,_,_,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at l
  have z : i < 1 := t.earlier 0 (by simp)
  have e : i = 0 := by omega
  subst i
  exact ⟨j,k,rfl,t.earlier 1 (by simp),t.earlier 2 (by simp)⟩
theorem first_three (s : Strict r) (u : Ordered r [a,b,c] W) :
    Cut r [a] [b,c] ∨ Triple r a b c := by
  obtain ⟨d,g⟩ := chart_exists r [a,b,c]
  have t := g.good s u.1.points u.2.1
  have q := (g.third u.1).mp u.2.2
  obtain ⟨i,j,rfl,x,y⟩ := triple_codes t g.length
  have ab : i.testBit 0 = true ↔ r a b := g.edge 0 1 (by simp) (by simp)
  have ac : j.testBit 0 = true ↔ r a c := g.edge 0 2 (by simp) (by simp)
  have bc : j.testBit 1 = true ↔ r b c := g.edge 1 2 (by simp) (by simp)
  have back := (top_iff s u.1.points).mp u.2.1
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at back
  have f : i=0 ∨ i=1 := by omega
  rcases f with rfl|rfl
  · have e : j=1 := by
      have k : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases k with rfl|rfl|rfl|rfl
      · exact False.elim (bad000 q)
      · rfl
      · exact False.elim (bad002 q)
      · exact False.elim (bad003 q)
    subst j
    right
    exact ⟨ac.mp (by decide),fun r => (by decide : ¬(0:Nat).testBit 0 = true) (ab.mpr r),
      back.1 b (.inl rfl),fun r => (by decide : ¬(1:Nat).testBit 1 = true) (bc.mpr r),
      back.2.1 c rfl⟩
  · have ab' := ab.mp (by decide)
    have ac' : r a c := by
      have k : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases k with rfl|rfl|rfl|rfl
      · exact False.elim (bad010 q)
      · exact ac.mp (by decide)
      · exact s.trans ab' (bc.mp (by decide))
      · exact ac.mp (by decide)
    left
    intro x h z l
    obtain rfl := List.mem_singleton.mp h
    rcases List.mem_cons.mp l with rfl|m
    · exact ab'
    obtain rfl := List.mem_singleton.mp m
    exact ac'
end Balance
end

section
namespace Balance
open Cover
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {a b c : α} {W : List (List α)} {p q : List α}
theorem Triple.chart (k : Triple r a b c) (s : Strict r) (nd : [a,b,c].Nodup) :
    Chart r [a,b,c] [0,0,1] := by
  obtain ⟨ac,ab,ba,bc,cb⟩ := k
  have ca : ¬r c a := fun x => s.irrefl a (s.trans ac x)
  have f : Top r [a,b,c] := by
    apply (top_iff s nd).mpr
    simp [ba,ca,cb]
  obtain ⟨d,g⟩ := chart_exists r [a,b,c]
  have t := g.good s nd f
  obtain ⟨i,j,rfl,x,y⟩ := triple_codes t g.length
  have u : i.testBit 0 ≠ true :=
    fun h => ab ((g.edge 0 1 (by simp) (by simp)).mp h)
  have v : j.testBit 0 = true := (g.edge 0 2 (by simp) (by simp)).mpr ac
  have w : j.testBit 1 ≠ true :=
    fun h => bc ((g.edge 1 2 (by simp) (by simp)).mp h)
  have e : i = 0 := by
    by_cases h : i=1
    · subst i;exact False.elim (u (by decide))
    omega
  have l : j=1 := by
    have d : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases d with rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : (0:Nat).testBit 0 ≠ true) v)
    · rfl
    · exact False.elim (w (by decide))
    · exact False.elim (w (by decide))
  subst i;subst j;exact g
theorem Triple.counts (k : Triple r a b c) (s : Strict r) (u : Uniform r [a,b,c] W) :
    [a,b,c].Pairwise (Low W) ∧ Balanced false [a,b,c] W := by
  have g := k.chart s u.points
  refine ⟨(g.third u).mpr exact001,?_⟩
  have neq : a ≠ b :=
    fun e => (List.nodup_cons.mp u.points).1 (by simp [e])
  have l : W.length = 3 := g.mass u |>.symm.trans (by decide)
  have v : count W b a = 1 :=
    (g.votes u (i:=0) (j:=1) (by simp) (by simp)).symm.trans (by decide)
  have p := u.flip (by simp) (by simp) neq
  exact ⟨a,by simp,b,by simp,neq,by simp [l];omega,by simp [l,v]⟩
theorem low_no_strict (m : p.Pairwise (Low W)) :
    ¬Balanced true p W := by
  rintro ⟨i,x,j,y,neq,a,b⟩
  simp only [Bool.toNat_true] at a b
  rcases Nat.lt_or_gt_of_ne (distinct_index x y neq) with h|h
  · have e := at_pair m x y h
    unfold Low at e
    omega
  · have e := at_pair m y x h
    unfold Low at e
    omega
inductive Blocks (r : α → α → Prop) : List α → Prop where
  | nil : Blocks r []
  | one {a : α} {p : List α} : Cut r [a] p → Blocks r p → Blocks r (a::p)
  | three {a b c : α} {p : List α} : Triple r a b c → Cut r [a,b,c] p →
      Blocks r p → Blocks r (a::b::c::p)
def Nonchain (r : α → α → Prop) (p : List α) : Prop :=
  ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ ¬r x y ∧ ¬r y x
omit [DecidableEq α] in
theorem Nonchain.tail (h : Nonchain r (a::p)) (c : Cut r [a] p) : Nonchain r p := by
  obtain ⟨x,hx,y,hy,ne,f,g⟩ := h
  rcases List.mem_cons.mp hx with rfl|l
  · rcases List.mem_cons.mp hy with rfl|m
    · exact False.elim (ne rfl)
    exact False.elim (f (c _ (by simp) _ m))
  rcases List.mem_cons.mp hy with rfl|m
  · exact False.elim (g (c _ (by simp) _ l))
  exact ⟨x,l,y,m,ne,f,g⟩
theorem Blocks.votes (s : Strict r) (t : Blocks r p) (u : Uniform r p W) :
    p.Pairwise (Low W) ∧ (Nonchain r p → Balanced false p W) := by
  induction t generalizing W with
  | nil => simp [Nonchain]
  | @one a p c _ ih =>
    obtain ⟨U,V,g⟩ := factor s c u
    obtain ⟨m,e⟩ := ih g.v
    exact ⟨g.combine (by simp) m,fun h => g.lift_right (e (h.tail c))⟩
  | @three a b c p k h _ ih =>
    obtain ⟨U,V,g⟩ := factor s h u
    obtain ⟨m,e⟩ := k.counts s g.u
    exact ⟨g.combine m (ih g.v).1,fun _ => g.lift_left e⟩
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {p q : List α} {a b c : α} {W : List (List α)}
theorem start (s : Strict r) (ker : ObstructionFree) (u : Ordered r (a::b::c::p) W) :
    Cut r [a] (b::c::p) ∨ (Triple r a b c ∧ Cut r [a,b,c] p) := by
  obtain ⟨d,g⟩ := chart_exists r (a::b::c::p)
  have f := ker d (g.good s u.1.points u.2.1) ((g.third u.1).mp u.2.2)
  by_cases hit : Cover.Crosses d 1
  · have e := Chart.cross (p:=[a,b,c]) (q:=p) g (f hit)
    obtain ⟨U,V,v⟩ := factor s e u.1
    rcases first_three s (v.split u.2.1 u.2.2).1 with l|m
    · left
      intro x i y j
      have j' : y ∈ [b,c]++p := j
      rcases List.mem_append.mp j' with k|k
      · exact l x i y k
      · exact e x (by simpa using Or.inl (List.mem_singleton.mp i) : x ∈ [a,b,c]) y k
    exact .inr ⟨m,e⟩
  exact .inl (Chart.cross (p:=[a]) (q:=b::c::p) g hit)
theorem decompose (s : Strict r) (ker : ObstructionFree) (u : Ordered r p W) :
    Blocks r p := by
  induction n : p.length using Nat.strongRecOn generalizing W p with
  | ind n ih =>
    match p with
    | [] => exact .nil
    | [a] => exact .one (by simp [Cut]) .nil
    | [a,b] =>
      have f := pair_good s u
      exact .one (by simpa [Cut] using f) (.one (by simp [Cut]) .nil)
    | a::b::c::p =>
      rcases start s ker u with l|⟨t,m⟩
      · obtain ⟨U,V,f⟩ := factor s l u.1
        apply Blocks.one l
        exact ih _ (by simp at n; simp;omega) (f.split u.2.1 u.2.2).2 rfl
      · obtain ⟨U,V,f⟩ := factor s m u.1
        apply Blocks.three t m
        exact ih _ (by simp at n;omega) (f.split u.2.1 u.2.2).2 rfl
def Special (r : α → α → Prop) (xs : List α) : Prop :=
  ∃ ys : List α, ys.Perm xs ∧ Blocks r ys
theorem extreme_iff (s : Strict r) (ker : ObstructionFree) (u : Uniform r p W) :
    ¬Balanced true p W ↔ Special r p := by
  constructor
  · intro l
    obtain ⟨q,e,v⟩ := u.arrange s (fun _ x _ y => no_pair l x y)
    exact ⟨q,e,decompose s ker v⟩
  · rintro ⟨q,e,k⟩ ⟨i,x,j,y,z,h,l⟩
    exact low_no_strict (k.votes s (u.replace e)).1
      ⟨i,e.symm.subset x,j,e.symm.subset y,z,h,l⟩
omit [DecidableEq α] in
theorem Nonchain.permute (h : Nonchain r p) (e : q.Perm p) : Nonchain r q := by
  obtain ⟨x,i,y,j,v⟩ := h
  exact ⟨x,e.symm.subset i,y,e.symm.subset j,v⟩
theorem minority (s : Strict r) (ker : ObstructionFree)
    (u : Uniform r p W) (n : Nonchain r p) : Balanced false p W := by
  by_cases z : Balanced true p W
  · obtain ⟨i,x,j,y,v,h,l⟩ := z
    refine ⟨i,x,j,y,v,?_⟩
    simp only [Bool.toNat_true,Bool.toNat_false] at h l ⊢
    omega
  obtain ⟨q,e,k⟩ := (extreme_iff s ker u).mp z
  obtain ⟨i,x,j,y,v,h,l⟩ := (k.votes s (u.replace e)).2 (n.permute e)
  exact ⟨i,e.subset x,j,e.subset y,v,h,l⟩
open Insert.Census
theorem one_third (ok : Insert.Census.Exhaustion)
    (inputs : Balance.Estimates) (s : Strict r) (u : Uniform r p W) (n : Nonchain r p) :
    ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ W.length ≤ 3 * count W a b ∧
        3 * count W a b ≤ 2 * W.length := by
  obtain ⟨a,x,b,y,z,h,l⟩ := minority s (impossible ok inputs) u n
  have f := u.flip x y z
  refine ⟨a,x,b,y,z,?_⟩
  simp only [Bool.toNat_false] at h l
  omega
theorem equality (ok : Insert.Census.Exhaustion)
    (inputs : Balance.Estimates) (s : Strict r) (u : Uniform r p W) :
    (¬∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ W.length < 3 * count W a b ∧
        3 * count W a b < 2 * W.length) ↔ Special r p := by
  rw [← extreme_iff s (impossible ok inputs) u]
  apply not_congr
  constructor
  · rintro ⟨a,x,b,y,z,l,h⟩
    have := u.flip x y z
    exact ⟨a,x,b,y,z,by simp only [Bool.toNat_true];omega⟩
  · rintro ⟨a,x,b,y,z,l,h⟩
    have := u.flip x y z
    simp only [Bool.toNat_true] at l h
    exact ⟨a,x,b,y,z,by omega⟩
end Balance
end

section
namespace Slots
open Insert Cover Tercio Insert.Census
variable {w : Word} {x k : Nat} {p : Nat → Bool}
def last (p : Nat → Bool) : Word → Nat
  | [] => 0
  | i::v => if (i::v).any p then last p v + 1 else 0
theorem last_length (p : Nat → Bool) (w : Word) : last p w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    rw [last,List.length_cons]
    split <;> omega
theorem last_zero (h : w.any p = false) : last p w = 0 := by
  cases w with
  | nil => rfl
  | cons i w => simp only [last,h,Bool.false_eq_true,ite_false]
theorem member_last (nd : w.Nodup) (m : x ∈ w) (a : p x = true) :
    w.idxOf x < last p w := by
  induction w with
  | nil => simp at m
  | cons i w ih =>
    have t : (i::w).any p = true := List.any_eq_true.mpr ⟨x,m,a⟩
    simp only [last,t,ite_true,idxOf_cons_eq]
    split
    · omega
    · next ne =>
      have h := ih (List.nodup_cons.mp nd).2 (by simpa [Ne.symm ne] using m)
      omega
theorem last_le (nd : w.Nodup) :
    last p w ≤ k ↔ ∀ x ∈ w, p x = true → w.idxOf x < k := by
  refine ⟨fun h x m a => Nat.lt_of_lt_of_le (member_last nd m a) h,?_⟩
  intro u
  induction w generalizing k with
  | nil => simp [last]
  | cons i w ih =>
    rw [last]
    split
    · next h =>
      obtain ⟨x,m,b⟩ := List.any_eq_true.mp h
      have low := u _ m b
      have g : last p w ≤ k-1 := by
        apply ih (List.nodup_cons.mp nd).2
        intro j a e
        have ne : i ≠ j := by rintro rfl;exact (List.nodup_cons.mp nd).1 a
        have t := u j (by simp [a]) e
        simp only [idxOf_cons_eq,ne,ite_false] at t
        omega
      omega
    · omega
theorem first_le (_m : x ∈ w) (g : p x = true) : w.findIdx p ≤ w.idxOf x := by
  apply Classical.byContradiction
  intro e
  have t := List.not_of_lt_findIdx (Nat.gt_of_not_le e)
  rw [List.getElem_idxOf] at t
  exact Bool.noConfusion (t.symm.trans g)
theorem le_first (nd : w.Nodup) (e : k ≤ w.length) :
    k ≤ w.findIdx p ↔ ∀ x ∈ w, p x = true → k ≤ w.idxOf x := by
  refine ⟨fun h _ m a => Nat.le_trans h (first_le m a),?_⟩
  intro u
  by_cases h : w.findIdx p < w.length
  · have t := u _ (List.getElem_mem h) List.findIdx_getElem
    rwa [nd.idxOf_getElem] at t
  omega
theorem in_take (nd : w.Nodup) (m : x ∈ w) :
    x ∈ w.take k ↔ w.idxOf x < k := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,l,rfl⟩
    rw [nd.idxOf_getElem]
    omega
  · intro l
    exact ⟨w.idxOf x,by have := List.idxOf_lt_length_of_mem m;omega,List.getElem_idxOf _⟩
theorem sum_eq {α : Type} (l : List α) {f g : α → Int} (h : ∀ a ∈ l, f a = g a) :
    total l f = total l g :=
  Int.le_antisymm (total_le _ (fun a m => Int.le_of_eq (h a m)))
    (total_le _ (fun a m => Int.le_of_eq (h a m).symm))
theorem sum_range {α : Type} (l : List α) (f : α → Int) (k : Nat) (b : k ≤ l.length)
    (h : ∀ j (a : j < l.length), f l[j] = if j < k then 1 else 0) :
    total l f = (k:Int) := by
  induction l generalizing k with
  | nil =>
    have e : k=0 := by simp at b;exact b
    simp [e,total]
  | cons i l ih =>
    have q : f i = if 0 < k then 1 else 0 := h 0 (by simp)
    rw [total,q,ih (k-1) (by simp at b;omega)]
    · split <;> omega
    · intro j a
      have u : f l[j] = if j+1 < k then 1 else 0 := h (j+1) (by simp [a])
      rw [u]
      split <;> split <;> omega
end Slots
end

section
namespace Slots
open Insert Cover Tercio Insert.Census
variable {w d js : Word} {x k n c : Nat}
@[simp] theorem visits_size (n p : Nat) (w : Word) :
    (visits n p w).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => simp [visits,ih]
theorem visits_bit {n x : Nat} (h : x < n) (w : Word) (p k : Nat)
    (a : k < (visits n p w).length) :
    (visits n p w)[k].testBit x = true ↔ p.testBit x = true ∨ x ∈ w.take k := by
  induction w generalizing p k with
  | nil => simp at a
  | cons i w ih =>
    cases k with
    | zero => simp [visits]
    | succ k =>
      have t : k < (visits n (addName n p i) w).length := by simpa using a
      simp only [visits,List.getElem_cons_succ,ih _ _ t,addName_bit h,List.take_succ_cons,
        List.mem_cons,Bool.or_eq_true,decide_eq_true_eq]
      simp only [or_assoc,eq_comm (a:=i) (b:=x)]
theorem mask_done (m : w ∈ orders d) (len : n ≤ d.length) (b : c < 2^n)
    (a : k < (visits n 0 w).length) :
    sub c (visits n 0 w)[k] = true ↔ last (Nat.testBit c) w ≤ k := by
  have nd := (orders_ok m).1
  have small (i) (e : c.testBit i = true) : i < n := by
    apply Classical.byContradiction
    intro g
    have q := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide : 2>0) (by omega : n ≤ i)))
    exact Bool.noConfusion (q.symm.trans e)
  have link (i) (e : c.testBit i = true) :
      (visits n 0 w)[k].testBit i = true ↔ w.idxOf i < k := by
    rw [visits_bit (small i e),in_take nd (every_index m (Nat.lt_of_lt_of_le (small i e) len))]
    simp
  rw [sub_true,last_le nd]
  exact ⟨fun h i _ e => (link i e).mp (h i e),
    fun h i e => (link i e).mpr (h i (every_index m (Nat.lt_of_lt_of_le (small i e) len)) e)⟩
theorem finish_eq (m : w ∈ orders d) (len : n ≤ d.length) (b : c < 2^n) :
    finish n c w = (last (Nat.testBit c) w : Int) := by
  refine sum_range _ _ _ (by rw [visits_size];exact last_length _ _) ?_
  intro j a
  have h := mask_done m len b a
  simp only [Scene.missing,h]
  split <;> split <;> omega
def anyOf (js : Word) (i : Nat) := decide (i ∈ js)
theorem one_seen (m : w ∈ orders d) (len : n ≤ d.length)
    (all : ∀ i ∈ js, i < n) (a : k < (visits n 0 w).length) :
    js.any (fun i => (visits n 0 w)[k].testBit i) = true ↔ w.findIdx (anyOf js) < k := by
  have nd := (orders_ok m).1
  have link (i) (h : i ∈ js) :
      (visits n 0 w)[k].testBit i = true ↔ w.idxOf i < k := by
    rw [visits_bit (all i h),in_take nd (every_index m (Nat.lt_of_lt_of_le (all i h) len))]
    simp
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,h,b⟩
    exact Nat.lt_of_le_of_lt (first_le (every_index m (Nat.lt_of_lt_of_le (all i h) len))
      (show anyOf js i = true from decide_eq_true h)) ((link _ h).mp b)
  · intro l
    rw [visits_size] at a
    have z := Nat.lt_trans l a
    have u : w[w.findIdx (anyOf js)] ∈ js := by
      have g : anyOf js w[w.findIdx (anyOf js)] = true := List.findIdx_getElem
      simpa only [anyOf,decide_eq_true_eq] using g
    exact ⟨_,u,(link _ u).mpr (by rwa [nd.idxOf_getElem])⟩
theorem arrival_eq (m : w ∈ orders d) (len : n ≤ d.length) (all : ∀ i ∈ js, i < n)
    (some : js ≠ []) : arrival n js w = (w.findIdx (anyOf js) : Int)+1 := by
  obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil _ some
  have lt : w.findIdx (anyOf js) < w.length := List.findIdx_lt_length_of_exists
    ⟨i,every_index m (Nat.lt_of_lt_of_le (all i h) len),decide_eq_true h⟩
  rw [← Int.natCast_succ]
  refine sum_range _ _ _ (by rw [visits_size];omega) ?_
  intro j a
  simp only [one_seen m len all a]
  split <;> split <;> omega
end Slots
end

section
namespace Slots
open Insert Cover Tercio
variable {e w : Word} {x y i j k : Nat}
theorem insert_erased (m : x ∈ w) : (w.erase x).insertIdx (w.idxOf x) x = w := by
  induction w with
  | nil => simp at m
  | cons a w ih =>
    by_cases h : a = x
    · simp [h]
    have b : x ∈ w := by simpa [Ne.symm h] using m
    simp [List.erase_cons_tail,h,List.idxOf_cons,ih b]
theorem slot_after_erase (m : x ∈ w) : w.idxOf x ≤ (w.erase x).length := by
  have v := List.idxOf_lt_length_of_mem m
  rw [List.length_erase_of_mem m]
  omega
theorem inserted (v : x ∉ e) (l : k ≤ e.length) :
    (e.insertIdx k x).erase x = e ∧ (e.insertIdx k x).idxOf x = k := by
  induction e generalizing k with
  | nil =>
    have i : k=0 := by simpa using l
    simp [i]
  | cons a e ih =>
    have d := not_or.mp (mt List.mem_cons.mpr v)
    cases k with
    | zero => simp
    | succ k =>
      have t := ih d.2 (by simpa using l : k ≤ e.length)
      simp [List.erase_cons_tail,Ne.symm d.1,List.idxOf_cons,t]
def jump (k i : Nat) : Nat := if i < k then i else i+1
theorem jump_iff (k i j : Nat) : jump k i < jump k j ↔ i < j := by
  unfold jump;split <;> split <;> omega
theorem idx_after (ne : y ≠ x) (l : k ≤ e.length) :
    (e.insertIdx k x).idxOf y = jump k (e.idxOf y) := by
  induction k generalizing e with
  | zero => simp [List.idxOf_cons,Ne.symm ne,jump]
  | succ k ih =>
    cases e with
    | nil => simp at l
    | cons a e =>
      have t := ih (by simpa using l : k ≤ e.length)
      by_cases q : a=y
      · simp [q,jump]
      simp only [List.insertIdx_succ_cons,idxOf_cons_eq,q,ite_false,t,jump]
      split <;> split <;> omega
theorem left_of (v : x ∉ e) (ne : y ≠ x) (l : k ≤ e.length) :
    (e.insertIdx k x).idxOf y < (e.insertIdx k x).idxOf x ↔ e.idxOf y < k := by
  rw [(inserted v l).2,idx_after ne l]
  unfold jump;split <;> omega
theorem right_of (v : x ∉ e) (ne : y ≠ x) (l : k ≤ e.length) :
    (e.insertIdx k x).idxOf x < (e.insertIdx k x).idxOf y ↔ k ≤ e.idxOf y := by
  rw [(inserted v l).2,idx_after ne l]
  unfold jump;split <;> omega
theorem neither {z} (a : y ≠ x) (b : z ≠ x) (l : k ≤ e.length) :
    (e.insertIdx k x).idxOf y < (e.insertIdx k x).idxOf z ↔ e.idxOf y < e.idxOf z := by
  rw [idx_after a l,idx_after b l,jump_iff]
end Slots
end

section
namespace Slots
open Insert Cover Tercio
variable {d w e : Word} {x y k : Nat}
def down (d : Word) (x i : Nat) := (d.getD x 0).testBit i
def up (d : Word) (x i : Nat) := down d i x
def lo (d : Word) (x : Nat) (w : Word) := last (down d x) w
def hi (d : Word) (x : Nat) (w : Word) := w.findIdx (up d x)
def Window (d : Word) (x : Nat) (e : Word) (k : Nat) :=
  lo d x e ≤ k ∧ k ≤ hi d x e
structure Reduced (d : Word) (x : Nat) (e : Word) : Prop where
  pm : (x::e).Perm (List.range d.length)
  respects : ∀ i (h : i < d.length) j, d[i].testBit j = true → i ≠ x → j ≠ x →
    e.idxOf j < e.idxOf i
theorem down_get (d : Word) {x : Nat} (a : x < d.length) :
    down d x = Nat.testBit d[x] := by
  funext j
  simp [down,List.getD,List.getElem?_eq_getElem a]
theorem down_small (t : Topological d) {x i} (v : down d x i = true) :
    x < d.length ∧ i < x := by
  by_cases a : x < d.length
  · rw [down_get d a] at v
    exact ⟨a,Balance.goes_back t v⟩
  simp [down,List.getD,List.getElem?_eq_none (Nat.le_of_not_gt a)] at v
theorem hi_len (d : Word) (x : Nat) (e : Word) : hi d x e ≤ e.length :=
  List.findIdx_le_length
theorem Window.len (h : Window d x e k) : k ≤ e.length := Nat.le_trans h.2 (hi_len _ _ _)
namespace Reduced
variable (p : Reduced d x e)
include p
theorem nd : e.Nodup :=
  (List.nodup_cons.mp (p.pm.nodup_iff.mpr List.nodup_range)).2
theorem fresh : x ∉ e := (List.nodup_cons.mp (p.pm.nodup_iff.mpr List.nodup_range)).1
theorem old (hx : y < d.length) (b : y ≠ x) : y ∈ e := by
  have g := p.pm.symm.subset (List.mem_range.mpr hx)
  simpa [b] using g
theorem full (t : Topological d) (h : Window d x e k) : e.insertIdx k x ∈ orders d := by
  apply mem_orders.mpr
  refine ⟨(List.perm_insertIdx x e h.len).trans p.pm,?_⟩
  intro i a j b
  have pred := Balance.goes_back t b
  by_cases f : i=x
  · subst i
    have ne := Nat.ne_of_lt pred
    apply (left_of p.fresh ne h.len).mpr
    exact (last_le p.nd).mp h.1 j (p.old (Nat.lt_trans pred a) ne) (by rwa [down_get d a])
  by_cases g : j=x
  · subst j
    apply (right_of p.fresh f h.len).mpr
    exact (le_first p.nd h.len).mp h.2 i (p.old a f) (by rwa [up,down_get d a])
  exact (neither g f h.len).mpr (p.respects _ a _ b f g)
end Reduced
theorem reduced_of (l : k ≤ e.length) (a : e.insertIdx k x ∈ orders d) :
    Reduced d x e := by
  have u := mem_orders.mp a
  refine ⟨(List.perm_insertIdx x e l).symm.trans u.1,?_⟩
  intro i h j b f g
  exact (neither g f l).mp (u.2 _ h _ b)
theorem legal_of (t : Topological d) (l : k ≤ e.length) (a : e.insertIdx k x ∈ orders d) :
    Window d x e k := by
  have p := reduced_of l a
  have u := mem_orders.mp a
  constructor
  · apply (last_le p.nd).mpr
    intro i _ h
    obtain ⟨b,v⟩ := down_small t h
    apply (left_of p.fresh (Nat.ne_of_lt v) l).mp
    exact u.2 x b i (by rwa [down_get d b] at h)
  · apply (le_first p.nd l).mpr
    intro i _ h
    unfold up at h
    obtain ⟨b,v⟩ := down_small t h
    apply (right_of p.fresh (Nat.ne_of_gt v) l).mp
    exact u.2 i b x (by rwa [down_get d b] at h)
theorem erase_properties (t : Topological d) (a : w ∈ orders d) (b : x < d.length) :
    Reduced d x (w.erase x) ∧ Window d x (w.erase x) (w.idxOf x) := by
  have m := every_index a b
  have g : (w.erase x).insertIdx (w.idxOf x) x ∈ orders d := by rwa [insert_erased m]
  exact ⟨reduced_of (slot_after_erase m) g,legal_of t (slot_after_erase m) g⟩
end Slots
end

section
namespace Slots
open Insert Cover Tercio
variable {d w e : Word} {x k : Nat}
theorem lo_fixed (t : Topological d) (p : Reduced d x e) (l : Window d x e k) :
    lo d x (e.insertIdx k x) = lo d x e := by
  have nd := (orders_ok (p.full t l)).1
  apply Nat.le_antisymm
  · apply (last_le nd).mpr
    intro i m a
    have ne := Nat.ne_of_lt (down_small t a).2
    have g : i ∈ e := ((List.mem_insertIdx l.len).mp m).resolve_left ne
    have lt := (last_le p.nd).mp l.1 _ g a
    rw [idx_after ne l.len,jump,if_pos lt]
    exact member_last p.nd g a
  · apply (last_le p.nd).mpr
    intro i m a
    have ne := Nat.ne_of_lt (down_small t a).2
    have g : i ∈ e.insertIdx k x := (List.mem_insertIdx l.len).mpr (.inr m)
    have h := member_last nd g a
    rw [idx_after ne l.len,jump] at h
    unfold lo
    split at h <;> omega
theorem hi_fixed (t : Topological d) (p : Reduced d x e) (l : Window d x e k) :
    hi d x (e.insertIdx k x) = hi d x e + 1 := by
  have nd := (orders_ok (p.full t l)).1
  have len : (e.insertIdx k x).length = e.length+1 := by
    rw [List.length_insertIdx,if_pos l.len]
  apply Nat.le_antisymm
  · have m := hi_len d x (e.insertIdx k x)
    change (e.insertIdx k x).findIdx (up d x) ≤ e.findIdx (up d x) + 1
    by_cases h : e.findIdx (up d x) < e.length
    · have a : up d x e[e.findIdx (up d x)] = true := List.findIdx_getElem
      have ne := Nat.ne_of_gt (down_small t a).2
      have g : e[e.findIdx (up d x)] ∈ e.insertIdx k x :=
        (List.mem_insertIdx l.len).mpr (.inr (List.getElem_mem h))
      have f := first_le g a
      rw [idx_after ne l.len,p.nd.idxOf_getElem,jump] at f
      split at f <;> omega
    · unfold hi at m
      omega
  · apply (le_first nd (by rw [len];exact Nat.succ_le_succ (hi_len _ _ _))).mpr
    intro i m a
    have ne := Nat.ne_of_gt (down_small t a).2
    have g : i ∈ e := ((List.mem_insertIdx l.len).mp m).resolve_left ne
    have b : hi d x e ≤ e.idxOf i := first_le g a
    have c := Nat.le_trans l.2 b
    rw [idx_after ne l.len,jump,if_neg (Nat.not_lt_of_le c)]
    omega
theorem ends (t : Topological d) (a : w ∈ orders d) (b : x < d.length) :
    lo d x w = lo d x (w.erase x) ∧ hi d x w = hi d x (w.erase x)+1 := by
  obtain ⟨p,h⟩ := erase_properties t a b
  have f := lo_fixed t p h
  have g := hi_fixed t p h
  rw [insert_erased (every_index a b)] at f g
  exact ⟨f,g⟩
def reflected (d : Word) (x : Nat) (w : Word) : Nat :=
  lo d x (w.erase x) + hi d x (w.erase x) - w.idxOf x
def mirror (d : Word) (x : Nat) (w : Word) : Word :=
  (w.erase x).insertIdx (reflected d x w) x
theorem reflection (t : Topological d) (a : w ∈ orders d) (b : x < d.length) :
    mirror d x w ∈ orders d ∧ mirror d x (mirror d x w) = w ∧
    pos w x + pos (mirror d x w) x = (lo d x w : Int) + ((hi d x w : Int)+1) := by
  obtain ⟨p,l,r⟩ := erase_properties t a b
  have h : Window d x (w.erase x) (reflected d x w) := by
    unfold reflected Window;omega
  have z : (mirror d x w).erase x = w.erase x ∧ (mirror d x w).idxOf x = reflected d x w :=
    inserted p.fresh h.len
  refine ⟨p.full t h,?_,?_⟩
  · change ((mirror d x w).erase x).insertIdx
      (lo d x ((mirror d x w).erase x) + hi d x ((mirror d x w).erase x) -
        (mirror d x w).idxOf x) x = w
    rw [z.1,z.2,show lo d x (w.erase x)+hi d x (w.erase x)-reflected d x w =
        w.idxOf x by unfold reflected;omega]
    exact insert_erased (every_index a b)
  · obtain ⟨m,n⟩ := ends t a b
    rw [pos,pos,z.2,reflected,m,n]
    omega
theorem reflect_perm (t : Topological d) (b : x < d.length) :
    ((orders d).map (mirror d x)).Perm (orders d) := by
  refine same (map_unique (nodup_orders d) ?_) (nodup_orders d) ?_
  · intro a h c k l
    have e := congrArg (mirror d x) l
    rwa [(reflection t h b).2.1,(reflection t k b).2.1] at e
  · intro w
    rw [List.mem_map]
    exact ⟨by rintro ⟨_,m,rfl⟩;exact (reflection t m b).1,
      fun m => ⟨_,(reflection t m b).1,(reflection t m b).2.1⟩⟩
theorem perm_total {α : Type} {s t : List α} (e : s.Perm t) (f : α → Int) :
    total s f = total t f := by
  rw [← mass_map,← mass_map]
  exact mass_perm (e.map f)
theorem mean_identity (t : Topological d) (b : x < d.length) :
    total (orders d) (fun w => pos w x + pos w x) =
    total (orders d) (fun w => (lo d x w : Int) + ((hi d x w : Int)+1)) := by
  have e := perm_total (reflect_perm t b) (fun w => pos w x)
  rw [← mass_map,List.map_map,mass_map] at e
  simp only [Function.comp_def] at e
  rw [total_add]
  have z : total (orders d) (fun w => pos w x + pos (mirror d x w) x) =
      total (orders d) (fun w => (lo d x w : Int) + ((hi d x w : Int)+1)) :=
    sum_eq _ (fun _ m => (reflection t m b).2.2)
  rwa [total_add,e] at z
end Slots
end

section
namespace Slots
open Insert Cover Tercio Insert.Census
variable {d w : Word} {s : Scene} {i : Nat}
theorem earlier_eq (h : s.fits d) (a : i < s.codes.length) :
    s.earlier i = (s.ambient d).getD i 0 := by
  have b := s.first h
  have g : i < (s.ambient d).length := Nat.lt_of_lt_of_le a (Scene.long_enough h)
  have f : s.codes[i] = (s.ambient d)[i] := by
    have q := congrArg (fun l : Word => l[i]?) b
    simpa [List.getElem?_take,a,List.getElem?_eq_getElem g] using q.symm
  simp [Scene.earlier,List.getD,List.getElem?_eq_getElem a,List.getElem?_eq_getElem g,f]
theorem finish_pred (t : Topological d) (h : s.fits d) (a : i < s.codes.length)
    (m : w ∈ orders (s.ambient d)) :
    finish s.codes.length (s.earlier i) w = (lo (s.ambient d) i w : Int) := by
  have v := Scene.long_enough h
  have g := Nat.lt_of_lt_of_le a v
  have q : s.earlier i < 2 ^ s.codes.length := by
    rw [earlier_eq h a,List.getD,List.getElem?_eq_getElem g,Option.getD_some]
    exact Nat.lt_of_lt_of_le ((s.order t).earlier i g)
      (Nat.pow_le_pow_right (by decide : 2>0) (Nat.le_of_lt a))
  rw [finish_eq m v q,earlier_eq h a]
  rfl
theorem succ_first (h : s.fits d) (b : s.after i ≠ [])
    (m : w ∈ orders (s.ambient d)) :
    (hi (s.ambient d) i w : Int) + 1 ≤ arrival s.codes.length (s.after i) w := by
  have g (j) (y : j ∈ s.after i) : j < s.codes.length :=
    List.mem_range.mp (List.mem_filter.mp y).1
  rw [arrival_eq m (Scene.long_enough h) g b]
  have z : hi (s.ambient d) i w ≤ w.findIdx (anyOf (s.after i)) := by
    apply List.findIdx_le_findIdx
    intro x _ v
    have k : x ∈ s.after i := by simpa [anyOf] using v
    have f := (List.mem_filter.mp k).2
    rw [earlier_eq h (g _ k)] at f
    exact f
  omega
theorem successor (t : Topological d) (h : s.fits d) (i : Nat) :
    s.bound d (.successor i) := by
  intro valid
  have a : i < s.codes.length := by
    simp only [Scene.available,Scene.eligible,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact valid.1.2
  have b : s.after i ≠ [] := by
    intro f
    simp [Scene.available,f] at valid
  have key := mean_identity (s.order t) (Nat.lt_of_lt_of_le a (Scene.long_enough h))
  have p := total_le (orders (s.ambient d)) (g := arrival s.codes.length (s.after i))
    (fun w m => succ_first h b (w:=w) m)
  have z := sum_eq (orders (s.ambient d))
    (f:=finish s.codes.length (s.earlier i))
    (g:=fun w => (lo (s.ambient d) i w : Int)) (fun w m => finish_pred t h a m)
  rw [total_add,total_add,← z] at key
  simp only [Scene.ordinary,Scene.value,Scene.error,Scene.waitTime,total_mul,total_sub,total_add]
  omega
end Slots
end

section
namespace Slots
open Insert Cover Tercio Insert.Census
structure Seven (d : Word) : Prop where
  height : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i, s.bound d (.height i)
  gap : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.gap i j)
  nested : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.nested i j)
  both : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.both i j)
  wait : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j k, s.bound d (.wait i j k)
  slope : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.slope i j)
  late : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ c j, s.bound d (.late c j)
theorem complete {d : Word} (t : Topological d) (p : Seven d) : RankBounds d :=
  ⟨p.height,fun _ _ _ h i => successor t h i,p.gap,p.nested,p.both,p.wait,p.slope,p.late⟩
def Bounds : Prop := ∀ d : Word, Topological d → Gap.Rare d → 4 ≤ d.length →
  Gap.Early (Balance.raiseBy 100 d) ∧ Seven (Balance.raiseBy 100 d)
theorem sufficient (b : Bounds) : Balance.Estimates := by
  intro d t q h
  exact ⟨(b d t q h).1,complete (Balance.raise_rare t q 100).1 (b d t q h).2⟩
open Balance
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {p : List α} {W : List (List α)}
theorem one_third (ok : Insert.Census.Exhaustion) (b : Bounds)
    (s : Strict r) (u : Uniform r p W) (n : Nonchain r p) :
    ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
      W.length ≤ 3 * Balance.count W x y ∧ 3 * Balance.count W x y ≤ 2 * W.length :=
  Balance.one_third ok (sufficient b) s u n
theorem equality (ok : Insert.Census.Exhaustion) (b : Bounds)
    (s : Strict r) (u : Uniform r p W) :
    (¬∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
      W.length < 3 * Balance.count W x y ∧ 3 * Balance.count W x y < 2 * W.length) ↔
      Special r p :=
  Balance.equality ok (sufficient b) s u
end Slots
end

section
namespace Balance
open Cover Tercio Insert
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {xs : List α} {W : List (List α)} {d : Word} {x y : α}
def lowQ (W : List (List α)) (x y : α) : Prop :=
  300000000 * count W y x ≤ 100000003 * W.length
def center (W : List (List α)) (x : α) : Int :=
  total W (fun w => (w.idxOf x:Int)+1)
def Direction : Prop := ∀ d : Word, Topological d →
  ∀ i j, i < d.length → j < d.length → i ≠ j →
  300000000 * (orders d).countP (vote i j) ≤ 100000003 * (orders d).length →
    center (orders d) i < center (orders d) j
def QPair (xs : List α) (W : List (List α)) : Prop :=
  ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧
    100000003 * W.length < 300000000 * count W x y ∧
    100000003 * W.length < 300000000 * count W y x
def QOrdered (r : α → α → Prop) (xs : List α) (W : List (List α)) : Prop :=
  Uniform r xs W ∧ Top r xs ∧ xs.Pairwise (lowQ W)
theorem Chart.qorder (g : Chart r xs d) (u : Uniform r xs W) :
    xs.Pairwise (lowQ W) ↔ Gap.Rare d := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro p i j lt e
    rw [g.length] at e
    have a := Nat.lt_trans lt e
    rw [g.mass u,g.votes u a e]
    exact p i j a e lt
  · intro p i j a b lt
    have j' : j < d.length := by rw [g.length];exact b
    have f := p i j lt j'
    rwa [g.mass u,g.votes u a b] at f
theorem Chart.center_eq (g : Chart r xs d) (u : Uniform r xs W) (a : x ∈ xs) :
    center (orders d) (xs.idxOf x) = center W x := by
  unfold center
  rw [← mass_map, ← mass_perm ((g.identify u).map _),List.map_map,← mass_map W]
  apply congrArg Tercio.mass
  apply List.map_congr_left
  intro w m
  simp only [Function.comp_apply,number_pos (u.perm m).subset a]
theorem Uniform.mean_order (u : Uniform r xs W) (s : Strict r) (z : Direction)
    (a : x ∈ xs) (b : y ∈ xs) (k : x ≠ y) (l : lowQ W x y) :
    center W x < center W y := by
  obtain ⟨p,e,t⟩ := exists_ext s u.points
  obtain ⟨d,g⟩ := chart_exists r p
  have v := u.replace e
  have nx := e.symm.subset a
  have ny := e.symm.subset b
  have i := List.idxOf_lt_length_iff.mpr nx
  have j := List.idxOf_lt_length_iff.mpr ny
  rw [← g.center_eq v nx,← g.center_eq v ny]
  apply z d (g.good s v.points t) _ _ (by rwa [g.length]) (by rwa [g.length]) (distinct_index nx ny k)
  rw [g.mass v,g.votes v i j,List.getElem_idxOf i,List.getElem_idxOf j]
  exact l
theorem Uniform.arrangeQ (u : Uniform r xs W) (s : Strict r) (z : Direction)
    (no : ¬QPair xs W) : ∃ p : List α, p.Perm xs ∧ QOrdered r p W := by
  obtain ⟨p,e,g⟩ := sorted (p:=fun x y => center W x ≤ center W y) xs
    (fun _ _ _ _ _ _ => Int.le_trans) (fun _ _ _ _ => Int.le_total _ _)
  have f : p.Pairwise (lowQ W) := by
    refine List.Pairwise.imp_of_mem ?_ g
    intro x y a b rxy
    have a' := e.subset a
    have b' := e.subset b
    by_cases xy : x = y
    · subst y
      have c : ¬0 < count W x x := by
        intro h
        obtain ⟨_,_,m⟩ := List.countP_pos_iff.mp h
        simp [before] at m
      unfold lowQ
      omega
    apply Classical.byContradiction
    intro h
    have l : lowQ W y x := Nat.le_of_not_lt (fun large =>
      no ⟨x,a',y,b',xy,large,Nat.lt_of_not_ge h⟩)
    exact Int.not_lt_of_ge rxy (u.mean_order s z b' a' (Ne.symm xy) l)
  refine ⟨p,e,u.replace e,?_,f⟩
  apply (top_iff s (e.nodup_iff.mpr u.points)).mpr
  apply List.Pairwise.imp_of_mem _ f
  intro a b x y k j
  have neq : b ≠ a := by rintro rfl;exact s.irrefl _ j
  have a1 := u.flip (e.subset y) (e.subset x) neq
  have a2 := u.zero (e.subset y) (e.subset x) j
  have a3 := u.pos s
  unfold lowQ at k
  omega
end Balance
end

section
namespace Balance
open Cover
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {a b c : α} {W U V : List (List α)} {p q : List α}
namespace Factor
variable (f : Factor r p q U V W)
include f
theorem lowQ_left (x : a ∈ p) (y : b ∈ p) : lowQ W a b ↔ lowQ U a b := by
  unfold lowQ
  rw [f.left y x,f.length,← Nat.mul_assoc,← Nat.mul_assoc (100000003:Nat)]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h (f.v.pos f.s),fun h => Nat.mul_le_mul_right _ h⟩
theorem lowQ_right (x : a ∈ q) (y : b ∈ q) : lowQ W a b ↔ lowQ V a b := by
  unfold lowQ
  rw [f.right y x,f.length,Nat.mul_left_comm,Nat.mul_left_comm (100000003:Nat)]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (f.u.pos f.s),fun h => Nat.mul_le_mul_left _ h⟩
theorem qsplit (t : Top r (p++q)) (m : (p++q).Pairwise (lowQ W)) :
    QOrdered r p U ∧ QOrdered r q V := by
  have h := f.split_top t
  have k := List.pairwise_append.mp m
  exact ⟨⟨f.u,h.1,List.Pairwise.imp_of_mem (fun x y => (f.lowQ_left x y).mp) k.1⟩,
    ⟨f.v,h.2,List.Pairwise.imp_of_mem (fun x y => (f.lowQ_right x y).mp) k.2.1⟩⟩
end Factor
theorem gapbad2 : ¬ Gap.Rare [0,0] := by
  intro t
  exact (by decide : ¬(300000000*(orders [0,0]).countP (vote 0 1) ≤ 100000003*(orders [0,0]).length))
    (t 0 1 (by decide) (by decide))
theorem gapbad000 : ¬ Gap.Rare [0,0,0] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem gapbad002 : ¬ Gap.Rare [0,0,2] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem gapbad003 : ¬ Gap.Rare [0,0,3] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem gapbad010 : ¬ Gap.Rare [0,1,0] := by
  intro t
  have h := t 1 2 (by decide) (by decide)
  revert h;decide
theorem pair_goodQ (s : Strict r) (u : QOrdered r [a,b] W) : r a b := by
  obtain ⟨d,g⟩ := chart_exists r [a,b]
  have z := g.length
  have h := g.good s u.1.points u.2.1
  have t := (g.qorder u.1).mp u.2.2
  obtain ⟨i,j,rfl⟩ : ∃ i j, d = [i,j] := by
    match d with
    | [i,j] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp at z
  have x : i < 1 := h.earlier 0 (by simp)
  have y : j < 2 := h.earlier 1 (by simp)
  have e : i = 0 := by omega
  subst i
  have f : j = 0 ∨ j = 1 := by omega
  rcases f with rfl|rfl
  · exact False.elim (gapbad2 t)
  exact (g.edge 0 1 (by simp) (by simp)).mp (by decide)
theorem first_threeQ (s : Strict r) (u : QOrdered r [a,b,c] W) :
    Cut r [a] [b,c] ∨ Triple r a b c := by
  obtain ⟨d,g⟩ := chart_exists r [a,b,c]
  have t := g.good s u.1.points u.2.1
  have q := (g.qorder u.1).mp u.2.2
  obtain ⟨i,j,rfl,x,y⟩ := triple_codes t g.length
  have ab : i.testBit 0 = true ↔ r a b := g.edge 0 1 (by simp) (by simp)
  have ac : j.testBit 0 = true ↔ r a c := g.edge 0 2 (by simp) (by simp)
  have bc : j.testBit 1 = true ↔ r b c := g.edge 1 2 (by simp) (by simp)
  have back := (top_iff s u.1.points).mp u.2.1
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at back
  have f : i=0 ∨ i=1 := by omega
  rcases f with rfl|rfl
  · have e : j=1 := by
      have k : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases k with rfl|rfl|rfl|rfl
      · exact False.elim (gapbad000 q)
      · rfl
      · exact False.elim (gapbad002 q)
      · exact False.elim (gapbad003 q)
    subst j
    right
    exact ⟨ac.mp (by decide),fun r => (by decide : ¬(0:Nat).testBit 0 = true) (ab.mpr r),
      back.1 b (.inl rfl),fun r => (by decide : ¬(1:Nat).testBit 1 = true) (bc.mpr r),
      back.2.1 c rfl⟩
  · have ab' := ab.mp (by decide)
    have ac' : r a c := by
      have k : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases k with rfl|rfl|rfl|rfl
      · exact False.elim (gapbad010 q)
      · exact ac.mp (by decide)
      · exact s.trans ab' (bc.mp (by decide))
      · exact ac.mp (by decide)
    left
    intro x h z l
    obtain rfl := List.mem_singleton.mp h
    rcases List.mem_cons.mp l with rfl|m
    · exact ab'
    obtain rfl := List.mem_singleton.mp m
    exact ac'
theorem qstart (s : Strict r) (ker : GapFree) (u : QOrdered r (a::b::c::p) W) :
    Cut r [a] (b::c::p) ∨ (Triple r a b c ∧ Cut r [a,b,c] p) := by
  obtain ⟨d,g⟩ := chart_exists r (a::b::c::p)
  have f := ker d (g.good s u.1.points u.2.1) ((g.qorder u.1).mp u.2.2)
  by_cases hit : Cover.Crosses d 1
  · have e := Chart.cross (p:=[a,b,c]) (q:=p) g (f hit)
    obtain ⟨U,V,v⟩ := factor s e u.1
    rcases first_threeQ s (v.qsplit u.2.1 u.2.2).1 with l|m
    · left
      intro x i y j
      have j' : y ∈ [b,c]++p := j
      rcases List.mem_append.mp j' with k|k
      · exact l x i y k
      · exact e x (by simpa using Or.inl (List.mem_singleton.mp i) : x ∈ [a,b,c]) y k
    exact .inr ⟨m,e⟩
  exact .inl (Chart.cross (p:=[a]) (q:=b::c::p) g hit)
theorem qdecompose (s : Strict r) (ker : GapFree) (u : QOrdered r p W) :
    Blocks r p := by
  induction n : p.length using Nat.strongRecOn generalizing W p with
  | ind n ih =>
    match p with
    | [] => exact .nil
    | [a] => exact .one (by simp [Cut]) .nil
    | [a,b] =>
      have f := pair_goodQ s u
      exact .one (by simpa [Cut] using f) (.one (by simp [Cut]) .nil)
    | a::b::c::p =>
      rcases qstart s ker u with l|⟨t,m⟩
      · obtain ⟨U,V,f⟩ := factor s l u.1
        apply Blocks.one l
        exact ih _ (by simp at n; simp;omega) (f.qsplit u.2.1 u.2.2).2 rfl
      · obtain ⟨U,V,f⟩ := factor s m u.1
        apply Blocks.three t m
        exact ih _ (by simp at n;omega) (f.qsplit u.2.1 u.2.2).2 rfl
end Balance
end

section
namespace Brightwell
open Balance Insert.Census Insert
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {p : List α} {W : List (List α)}
theorem split (ok : Insert.Census.Exhaustion) (order : Direction) (b : Slots.Bounds)
    (s : Strict r) (u : Uniform r p W) : ¬QPair p W ↔ Special r p := by
  constructor
  · intro no
    obtain ⟨q,e,v⟩ := u.arrangeQ s order no
    exact ⟨q,e,qdecompose s (no_core ok (Slots.sufficient b)) v⟩
  · intro k
    obtain ⟨q,e,t⟩ := k
    have low := low_no_strict (t.votes s (u.replace e)).1
    rintro ⟨x,a,y,c,xy,m,n⟩
    exact low ⟨x,e.symm.subset a,y,e.symm.subset c,xy,
      by simp only [Bool.toNat_true];omega⟩
theorem gap (ok : Insert.Census.Exhaustion) (order : Direction) (b : Slots.Bounds)
    (s : Strict r) (u : Uniform r p W) (other : ¬ Special r p) :
    ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
      100000003 * W.length < 300000000 * Balance.count W x y ∧
      300000000 * Balance.count W x y < 199999997 * W.length := by
  have yes : QPair p W := Classical.byContradiction
    (fun no => other ((split ok order b s u).mp no))
  obtain ⟨x,a,y,c,xy,m,n⟩ := yes
  have v := u.flip a c xy
  exact ⟨x,a,y,c,xy,m,by omega⟩
theorem dichotomy (ok : Insert.Census.Exhaustion) (order : Direction) (b : Slots.Bounds)
    (s : Strict r) (u : Uniform r p W) (n : Nonchain r p) :
    (∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ W.length ≤ 3 * Balance.count W x y ∧
       3 * Balance.count W x y ≤ 2 * W.length) ∧
    ((¬QPair p W) ↔ Special r p) ∧
    ((¬∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ W.length < 3 * Balance.count W x y ∧
       3 * Balance.count W x y < 2 * W.length) ↔ Special r p) :=
  ⟨Slots.one_third ok b s u n,split ok order b s u,Slots.equality ok b s u⟩
end Brightwell
end

section
namespace Rank
open Cover Insert Tercio Slots
def N (d : Word) : Int := (orders d).length
def H (d : Word) (i : Nat) : Int := total (orders d) (fun w => pos w i)
def M (d : Word) (c : Nat) : Int := total (orders d) (fun w => (last c.testBit w : Int))
def W (d : Word) (i : Nat) : Int := H d i - M d (d.getD i 0)
def V (d : Word) (i j : Nat) : Int := ((orders d).countP (vote i j) : Int)
def between (d : Word) (i j : Nat) : Nat :=
  (List.range i).countP (fun k => (d.getD i 0).testBit k &&
    decide ((d.getD j 0) &&& (d.getD k 0) = d.getD j 0))
def Parallel (d : Word) (i j : Nat) : Prop :=
  i < j ∧ j < d.length ∧ (d.getD j 0).testBit i = false
def wt (n c : Nat) := (List.range n).countP c.testBit
def lost (n c : Nat) (w : Word) :=
  decide (w.findIdx (fun i => decide (n-1 ≤ i)) < last c.testBit w)
def B (d : Word) (n c : Nat) : Int := ((orders d).countP (lost n c) : Int)
def factor (n c j : Nat) : Int :=
  let v := j - wt n c
  if v < 3 then 0 else 5 * ((v : Int)+3)
def Late (d : Word) (n c j : Nat) : Prop :=
  1000000*(6*27345*H d (j-1)) ≤ 1000000*(6*(20000*(j:Int)+60948)*N d +
    6*7345*M d c + 27345*factor n c j*B d n c) + 3*6*27345*N d
structure Pairs (d : Word) : Prop where
  distance : ∀ i j, i < j → j < d.length →
    3*12500000*(H d j-H d i) + 3*((j-i:Nat):Int)*N d ≥ 2*12500000*((j-i:Nat):Int)*N d ∧
    12*12500000*(H d j-H d i)+12*((j-i:Nat):Int)*N d ≥ 12500000*(9*((j-i:Nat):Int)-2)*N d
  nested : ∀ i j, Parallel d i j → InMask (d.getD j 0) (d.getD i 0) →
    i < 12 → 12*1000000*(H d j-H d i)+12*N d ≥
      1000000*(4*N d + 3*(H d i-M d (d.getD j 0)+(between d i j:Int)*N d))
  two : ∀ i j, Parallel d i j →
    2000*(H d j-H d i) ≥ 774*N d + 147*(W d i+W d j)
  one : ∀ i j, Parallel d i j → ∀ k, k=i ∨ k=j →
    5000*(H d j-H d i) ≥ 2265*N d + 469*W d k
  slope : ∀ i j, Parallel d i j → 
    100000000*(3*(H d j-H d i) + 15*V d i j) + 3*N d ≥ 700000000*N d
def Tight (d : Word) :=
  ∀ i, i < d.length → -211*N d ≤ 125*(H d i-((i:Int)+1)*N d) ∧
    125*(H d i-((i:Int)+1)*N d) ≤ 211*N d
structure Facts (d : Word) : Prop where
  close : Tight d
  first : d.count 0 = 2 → 200000000*H d 0 ≤ 300000006*N d
  early : Gap.Early d
  pair : Pairs d
  late : ∀ n c j, 1 ≤ j → j ≤ n → c < 2^(n-1) → c ∈ d.drop n → n ≤ 12 → Late d n c j
def Inputs : Prop := ∀ d : Word, Topological d → Gap.Rare d → 4 ≤ d.length →
  Facts (Balance.raiseBy 100 d)
theorem mass_pos {d : Word} (t : Topological d) : 0 < N d :=
  by have h := List.length_pos_iff.mpr (orders_nonempty t);unfold N;omega
theorem M_nonneg (d : Word) (c : Nat) : 0 ≤ M d c :=
  total_nonneg _ (fun _ => Int.natCast_nonneg _)
theorem M_zero (d : Word) : M d 0 = 0 := by
  apply total_zero
  intro w
  have e : w.any (Nat.testBit 0) = false := List.any_eq_false.mpr
    (by intro i _;simp)
  simp [last_zero e]
end Rank
end

section
namespace Rank
open Cover Insert Tercio Slots Insert.Census Balance
variable {d : Word} {s : Scene}
theorem pad_crown (d : Word) : pad (crown d) = crown (pad d) := by
  have u : raiseCode (2^d.length-1) = 2^(d.length+1)-1 := by
    have := Nat.two_pow_pos d.length
    rw [raiseCode,Nat.pow_succ]
    omega
  simp [crown,pad,u]
theorem pad_raise (n : Nat) (d : Word) : pad (raiseBy n d) = raiseBy n (pad d) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [raiseBy,pad_crown,ih]
theorem pad_rare (q : Gap.Rare d) : Gap.Rare (pad d) := by
  intro i j h b
  rw [padded_length] at b
  cases j with
  | zero => omega
  | succ j =>
    rw [← (pad_orders d).length_eq,← (pad_orders d).countP_eq,List.length_map,List.countP_map]
    cases i with
    | zero =>
      have f : (orders d).countP (vote 0 (j+1) ∘ shift) = 0 := by
        apply List.countP_eq_zero.mpr
        intro w _; simp [vote,shift]
      simp [f]
    | succ i =>
      have e : vote (i+1) (j+1) ∘ shift = vote i j := by
        funext w
        exact shift_vote w i j
      rw [e]
      exact q i j (by omega) (by omega)
theorem both_sides (u : Inputs) (t : Topological d) (q : Gap.Rare d) (l : 4 ≤ d.length) :
    Facts (raiseBy 100 d) ∧ Facts (pad (raiseBy 100 d)) := by
  refine ⟨u d t q l,?_⟩
  rw [pad_raise]
  exact u _ (pad_order t) (pad_rare q) (by simp;omega)
theorem ambient_facts (s : Scene) (u : Facts d) (v : Facts (pad d)) : Facts (s.ambient d) := by
  cases e : s.aug <;> simp only [Scene.ambient,e,Bool.false_eq_true,ite_true,ite_false] <;> assumption
theorem pending (h : s.fits d) {c : Nat} (a : c ∈ s.request.need) :
    c ∈ d.drop s.stem.length := by
  obtain ⟨l,rfl,_,_,p⟩ := h
  simpa using p c a
theorem two_only (h : s.fits d) (a : s.live = true) (b : s.aug = false)
    (e : s.stem.count 0 = 2) : d.count 0 = 2 := by
  have k : 0 ∈ s.request.ban := by simpa [Scene.live,b] using a
  obtain ⟨l,rfl,_,g,_⟩ := h
  rw [List.count_append,List.count_eq_zero.mpr (g 0 k),e]
theorem ppair (h : s.fits d) {i j : Nat} (x : s.parallel i j = true) :
    Parallel (s.ambient d) i j ∧ i < s.codes.length ∧ j < s.codes.length := by
  have a := Scene.long_enough h
  simp only [Scene.parallel,Scene.pair,Scene.eligible,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at x
  have v : j < s.codes.length := by omega
  have g : (s.earlier j).testBit i = false := by exact x.2
  rw [earlier_eq h v] at g
  exact ⟨⟨by omega,by omega,g⟩,by omega,v⟩
theorem wait_sum (t : Topological d) (h : s.fits d) {i : Nat} (a : i < s.codes.length) :
    total (orders (s.ambient d)) (s.waitTime i) = W (s.ambient d) i := by
  unfold Scene.waitTime W H M
  rw [total_sub]
  congr 1
  apply sum_eq
  intro w m
  rw [finish_pred t h a m]
  rfl
theorem shorten (p : Nat → Bool) {i n : Nat} (a : i ≤ n)
    (e : ∀ k, i ≤ k → p k = false) : (List.range n).countP p = (List.range i).countP p := by
  induction n with
  | zero =>
    have u : i=0 := by omega
    rw [u]
  | succ n ih =>
    by_cases h : i ≤ n
    · simp [List.range_succ,List.countP_append,e n h,ih h]
    · have u : i=n+1 := by omega
      rw [u]
theorem between_eq (t : Topological d) (h : s.fits d) {i j : Nat}
    (a : i < s.codes.length) (b : j < s.codes.length) :
    s.between i j = between (s.ambient d) i j := by
  have u := Scene.long_enough h
  unfold Scene.between between
  rw [earlier_eq h a,earlier_eq h b,shorten _ (Nat.le_of_lt a)]
  · apply List.countP_congr
    intro k x
    have e := Nat.lt_trans (List.mem_range.mp x) a
    simp [earlier_eq h e,sub,Cover.included]
  · intro k x
    have z : ((s.ambient d).getD i 0).testBit k = false := by
      have g := Nat.lt_of_lt_of_le a u
      rw [List.getD,List.getElem?_eq_getElem g,Option.getD_some]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ((s.order t).earlier i g)
        (Nat.pow_le_pow_right (by decide : 2>0) x))
    rw [z];rfl
end Rank
end

section
namespace Rank
open Cover Insert Tercio Slots Insert.Census Balance
variable {d : Word} {s : Scene}
theorem combined (u : Facts d) (i j : Nat) (a : i < j) (b : j < d.length) :
    10000*(Scene.spacing (j-i) * N d) ≤ 300000000*(H d j-H d i) + 24*((j-i:Nat):Int)*N d := by
  have ai : 0 ≤ ((j-i:Nat):Int)*N d := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rw [Int.natCast_sub (Nat.le_of_lt a),Int.sub_mul] at ai
  obtain ⟨p,q⟩ := u.pair.distance _ _ a b
  have x := (u.close i (by omega)).2
  have y := (u.close j b).1
  unfold Scene.spacing
  simp only [Int.natCast_sub (Nat.le_of_lt a),Int.sub_mul,Int.add_mul,Int.one_mul,
    Int.mul_assoc] at p q x y ⊢
  simp only [Int.max_def]
  split <;> split <;> simp only [Int.sub_mul,Int.mul_assoc] <;> omega
theorem gap (h : s.fits d) (u : Facts (s.ambient d)) (i j : Nat) :
    s.bound d (.gap i j) := by
  intro v
  have a := s.long_enough h
  simp only [Scene.available,Scene.pair,Scene.eligible,Bool.and_eq_true,decide_eq_true_eq] at v
  have q := combined u i j (by omega) (by omega)
  simp only [Scene.ordinary,Scene.value,Scene.error,total_add,total_mul,total_sub,total_const]
  simp only [Int.mul_assoc] at q ⊢
  unfold N H at q
  omega
theorem both (t : Topological d) (h : s.fits d) (u : Facts (s.ambient d)) (i j : Nat) :
    s.bound d (.both i j) := by
  intro v
  obtain ⟨p,a,b⟩ := ppair h (i:=i) (j:=j) v
  have q := u.pair.two _ _ p
  simp only [Scene.ordinary,Scene.value,Scene.error,total_add,total_mul,total_sub,total_const,
    wait_sum t h a,wait_sum t h b]
  unfold H N at q
  omega
theorem wait (t : Topological d) (h : s.fits d) (u : Facts (s.ambient d)) (i j k : Nat) :
    s.bound d (.wait i j k) := by
  intro v
  simp only [Scene.available,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at v
  obtain ⟨p,a,b⟩ := ppair h v.1
  have q := u.pair.one _ _ p k v.2
  have e : k < s.codes.length := by omega
  simp only [Scene.ordinary,Scene.value,Scene.error,total_add,total_mul,total_sub,total_const,wait_sum t h e]
  unfold H N at q
  omega
theorem slope (h : s.fits d) (u : Facts (s.ambient d)) (i j : Nat) :
    s.bound d (.slope i j) := by
  intro v
  have q := u.pair.slope i j (ppair h (i:=i) (j:=j) v).1
  simp only [Scene.ordinary,Scene.value,Scene.error,inversion,total_add,total_sub,total_mul,hits,total_const]
  unfold H N V at q
  omega
theorem nested (size : s.stem.length ≤ 12) (t : Topological d) (h : s.fits d) (u : Facts (s.ambient d)) (i j : Nat) :
    s.bound d (.nested i j) := by
  intro v
  simp only [Scene.available,Bool.and_eq_true,sub_true] at v
  obtain ⟨p,a,b⟩ := ppair h v.1
  rw [earlier_eq h a,earlier_eq h b] at v
  have size' : s.codes.length ≤ 13 := by unfold Scene.codes;split <;> first | omega | rw [padded_length];omega
  have q := u.pair.nested _ _ p v.2 (by have := p.1;omega)
  have e : total (orders (s.ambient d)) (finish s.codes.length (s.earlier j)) =
      M (s.ambient d) ((s.ambient d).getD j 0) := by
    exact sum_eq _ (fun _ m => finish_pred t h b m)
  simp only [Scene.ordinary,Scene.value,Scene.error,total_add,total_mul,total_sub,total_const,e,between_eq t h a b]
  unfold H N at q
  omega
end Rank
end

section
namespace Rank
open Cover Insert Tercio Slots Insert.Census
variable {d w : Word} {s : Scene} {n i c j : Nat}
theorem first_high (n : Nat) (w : Word) :
    (front n w).takeWhile (fun i => i != n-1) =
      w.take (w.findIdx (fun i => decide (n-1 ≤ i))) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    unfold front at *
    rw [List.takeWhile_cons,List.findIdx_cons]
    by_cases v : i < n
    · simp only [decide_eq_true v,ite_true,List.takeWhile_cons,bne_iff_ne,decide_eq_true_eq]
      split
      · next h => simp [show ¬n-1 ≤ i by omega,ih]
      · next h => simp [show n-1 ≤ i by omega]
    · simp [v,show n-1 ≤ i by omega]
theorem carried (m : w ∈ orders d) (len : n ≤ d.length) (b : c < 2^n) (k : Nat) :
    sub c (carry 0 (w.take k)) = true ↔ last (Nat.testBit c) w ≤ k := by
  have nd := (orders_ok m).1
  have inside (i) (p : c.testBit i = true) : i ∈ w := by
    apply every_index m
    apply Classical.byContradiction
    intro x
    have q := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide : 2>0) (by omega : n ≤ i)))
    exact Bool.noConfusion (q.symm.trans p)
  have link (i) (p : c.testBit i = true) :
      (carry 0 (w.take k)).testBit i = true ↔ w.idxOf i < k := by
    rw [bit_carry,in_take nd (inside i p)]
    simp
  rw [sub_true,last_le nd]
  exact ⟨fun h i _ e => (link i e).mp (h i e),
    fun h i e => (link i e).mpr (h i (inside i e) e)⟩
theorem late_event (m : w ∈ orders d) (len : n ≤ d.length) (b : c < 2^(n-1)) :
    failBlock n c (front n w) = true ↔ lost n c w = true := by
  rw [failBlock,first_high,lost,Bool.not_eq_true',← Bool.not_eq_true,carried m (by omega : n-1 ≤ d.length) b,
    decide_eq_true_eq]
  omega
theorem B_zero (d : Word) (n : Nat) : B d n 0 = 0 := by
  unfold B
  rw [List.countP_eq_zero.mpr]
  · rfl
  intro w _
  have e : w.any (Nat.testBit 0) = false := List.any_eq_false.mpr
    (by intro i _;simp)
  simp [lost,last_zero e]
theorem penalty_eq (l : s.codes.length ≤ d.length) (b : c < 2^(s.codes.length-1)) (j : Nat) :
    total (orders d) (fun w => s.penalty c j (front s.codes.length w)) =
      5000*factor s.codes.length c j * B d s.codes.length c := by
  have e : s.multiplicity c j = 5000*factor s.codes.length c j := by
    let z := j - wt s.codes.length c
    change (if z < 3 then 0 else 25000*((z:Int)+3)) = 5000*(if z<3 then 0 else 5*((z:Int)+3))
    split <;> omega
  unfold Scene.penalty B
  rw [hits,e]
  congr 2
  exact List.countP_congr (fun _ m => late_event m l b)
theorem integer_late (e : Late d n c j) :
    10000*(30000*H d (j-1) - 8059*M d c - 5000*factor n c j * B d n c -
      Scene.offset j * N d) ≤ 900*N d := by
  have p := ceiling_product (30000 * (20000*(j:Int)+60948)) 27345 (by decide)
  have a : 0 ≤ N d := Int.natCast_nonneg _
  have r := Int.mul_le_mul_of_nonneg_right p a
  change _ ≤ Scene.offset j * 27345 * N d at r
  rw [Int.mul_comm (Scene.offset j) 27345] at r
  unfold Late at e
  have f := M_nonneg d c
  simp only [Int.mul_assoc] at e r ⊢
  omega
theorem late (size : s.stem.length ≤ 12) (h : s.fits d) (u : Facts d) (c j : Nat) :
    s.bound d (.late c j) := by
  intro v
  have l := s.long_enough h
  simp only [Scene.available,Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem,
    decide_eq_true_eq] at v
  have a := v.1.1
  simp only [Scene.ambient,a,Bool.false_eq_true,ite_false] at l ⊢
  have m := pending h v.1.2
  have e : s.codes = s.stem := by simp [Scene.codes,a]
  rw [← e] at m
  obtain ⟨_,b,f,g⟩ := v.2
  have q := integer_late (u.late _ _ _ f g b m (by rwa [e]))
  have r : c < 2^s.codes.length := Nat.lt_of_lt_of_le b
    (Nat.pow_le_pow_right (by decide : 2>0) (by omega))
  have p : total (orders d) (finish s.codes.length c) = M d c :=
    sum_eq _ (fun _ w => finish_eq w l r)
  simp only [Scene.ordinary,Scene.error,total_sub,total_mul,p,penalty_eq l b,total_const]
  exact q
end Rank
end

section
namespace Rank
open Cover Insert Tercio Slots Insert.Census Balance
variable {d : Word} {s : Scene} {i : Nat}
theorem shift_N (d : Word) : N (pad d) = N d := by
  unfold N
  rw [← (pad_orders d).length_eq,List.length_map]
theorem shift_H (d : Word) (i : Nat) : H (pad d) (i+1) = H d i + N d := by
  unfold H
  rw [pad_total]
  have v : (fun w => pos w (i+1)) ∘ shift = fun w => pos w i + 1 := by
    funext w
    simp [pos,shift_pos]
  rw [v,total_add,total_const,Int.one_mul,N]
theorem direct (u : Facts d) (a : i < d.length) :
    30000*H d i ≤ (30000*((i+1:Nat):Int)+50640)*N d := by
  have x := (u.close _ a).2
  simp only [Int.add_mul,Int.natCast_succ,Int.one_mul,Int.mul_assoc] at x ⊢
  omega
theorem empty_late (size : s.stem.length ≤ 12) (u : Facts d) (h : s.fits d) (a : s.aug = true) (b : i < s.stem.length) :
    10000*(30000*H d i - Scene.offset (i+1)*N d) ≤ 900*N d := by
  have p := pending h (c:=0) (List.contains_iff_mem.mp a)
  have x := integer_late (u.late _ _ (i+1) (by omega) (by omega) (Nat.two_pow_pos _) p size)
  rw [B_zero,M_zero,Int.mul_zero,Int.mul_zero,Nat.add_sub_cancel] at x
  omega
theorem short_height (x y : ℤ) (p : 200000000*x ≤ 300000006*y) :
    10000*(30000*x-45000*y) ≤ 3*3*y := by omega
theorem plain_height (x y a : ℤ) (p : 30000*x ≤ a*y) :
    10000*(30000*x-a*y) ≤ 3*0*y := by omega
theorem long_height (x y a b : ℤ) (nn : 0 ≤ y) (p : 30000*x ≤ a*y)
    (q : 10000*(30000*x-b*y) ≤ 900*y) :
    10000*(30000*(x+y)-(30000+min a b)*y) ≤ 3*300*y := by
  rw [Int.add_mul,Int.min_def]
  split <;> omega
theorem value_height (s : Scene) (d : Word) (i : ℕ) :
    total (orders d) (fun w => s.ordinary w (.height i)) =
    30000*H d i - s.heightCap i*N d := by
  rw [show (fun w => s.ordinary w (.height i)) = (fun w => 30000*pos w i - s.heightCap i) from rfl]
  rw [total_sub,total_mul,total_const]
  rfl

theorem short_cap (b : s.aug = false) (i : ℕ) :
    s.heightCap i = if s.stem.count 0 = 2 ∧ i = 0 then 45000
      else 30000*((i+1:ℕ):ℤ)+50640 := by
  simp only [Scene.heightCap,Scene.extra,b,Bool.false_eq_true,ite_false,Nat.sub_zero]

theorem short_err (b : s.aug = false) (i : ℕ) :
    s.error (.height i) = if s.stem.count 0 = 2 ∧ i = 0 then 3 else 0 := by
  simp only [Scene.error,b,Bool.false_eq_true,ite_false]

theorem long_cap (b : s.aug = true) (i : ℕ) :
    s.heightCap (i+1) = 30000 + min (30000*((i+1:ℕ):ℤ)+50640) (Scene.offset (i+1)) := by
  have e : i+1+1-s.extra = i+1 := by rw [Scene.extra,if_pos b,Nat.add_sub_cancel]
  unfold Scene.heightCap
  dsimp only
  rw [if_pos b]
  exact congrArg (fun k : ℕ => 30000 + min (30000*(k:ℤ)+50640) (Scene.offset k)) e

theorem long_err (b : s.aug = true) (i : ℕ) : s.error (.height i) = 300 := by
  simp only [Scene.error,b,ite_true]

theorem height_padded (size : s.stem.length ≤ 12) (u : Facts d)
    (h : s.fits d) (b : s.aug = true) (i : ℕ) (t : i < s.stem.length) (z : i < d.length) :
    10000*(30000*H (pad d) (i+1)-s.heightCap (i+1)*N (pad d)) ≤
      3*s.error (.height (i+1))*N (pad d) := by
  rw [shift_H,shift_N,long_cap b,long_err b]
  exact long_height _ _ _ _ (Int.natCast_nonneg _) (direct u z) (empty_late size u h b t)

theorem height_base (u : Facts d) (v : s.live = true) (h : s.fits d)
    (b : s.aug = false) (i : ℕ) (z : i < d.length) :
    10000*(30000*H d i - s.heightCap i*N d) ≤ 3*s.error (.height i)*N d := by
  rw [short_cap b,short_err b]
  by_cases e : s.stem.count 0 = 2 ∧ i = 0
  · rw [if_pos e,if_pos e,e.2]
    exact short_height _ _ (u.first (two_only h v b e.1))
  rw [if_neg e,if_neg e]
  exact plain_height _ _ _ (direct u z)

theorem height (size : s.stem.length ≤ 12) (u : Facts d) (v : s.live = true) (h : s.fits d) (i : Nat) :
    s.bound d (.height i) := by
  intro valid
  rw [value_height]
  have a := s.long_enough h
  simp only [Scene.available,Scene.eligible,decide_eq_true_eq] at valid
  cases b : s.aug with
  | false =>
    have e : s.ambient d = d := by simp [Scene.ambient,b]
    rw [e] at a ⊢
    exact height_base u v h b i (lt_of_lt_of_le valid.2 a)
  | true =>
    have e : s.ambient d = pad d := by simp [Scene.ambient,b]
    rw [e] at a ⊢
    rw [padded_length] at a
    simp only [Scene.extra,Scene.codes,b,ite_true,padded_length] at valid a
    cases i with
    | zero => omega
    | succ i => exact height_padded size u h b i (by omega) (by omega)
theorem seven {d : Word} (t : Topological d) (u : Facts d) (v : Facts (pad d)) : Seven d :=
  ⟨fun _ a b h => height b u a h,
   fun s _ _ h => gap h (ambient_facts s u v),
   fun s _ b h => nested b t h (ambient_facts s u v),
   fun s _ _ h => both t h (ambient_facts s u v),
   fun s _ _ h => wait t h (ambient_facts s u v),
   fun s _ _ h => slope h (ambient_facts s u v),
   fun _ _ b h => late b h u⟩
theorem sufficient (u : Inputs) : Slots.Bounds := by
  intro d t q h
  obtain ⟨a,b⟩ := both_sides u t q h
  exact ⟨a.early,seven (raise_rare t q 100).1 a b⟩
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {p : List α} {W : List (List α)}
theorem one_third (ok : Insert.Census.Exhaustion) (b : Inputs)
    (s : Strict r) (u : Uniform r p W) (n : Nonchain r p) :
    ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
      W.length ≤ 3 * Balance.count W x y ∧ 3 * Balance.count W x y ≤ 2 * W.length :=
  Slots.one_third ok (sufficient b) s u n
theorem equality (ok : Insert.Census.Exhaustion) (b : Inputs)
    (s : Strict r) (u : Uniform r p W) :
    (¬∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
      W.length < 3 * Balance.count W x y ∧ 3 * Balance.count W x y < 2 * W.length) ↔
      Special r p :=
  Slots.equality ok (sufficient b) s u
end Rank
end
namespace Averages
open Insert Tercio Cover Rank
def lastSlot (c:ℕ) : List ℕ → ℕ :=
  List.rec (motive:=fun _ => ℕ) 0 (fun i v n => if (i::v).any c.testBit then n+1 else 0)

def inequalities (d : List ℕ) (s : List (List ℕ)) : Prop :=
let L:=List ℕ
let N:ℤ:=s.length
let p i:=d.getD i 0
let h i:=(s.map fun w=>(w.idxOf i:ℤ)+1).sum
let r := lastSlot
let m c:ℤ:=(s.map fun w=>Int.ofNat (r c w)).sum
((∀i,i<d.length→let b:=125*(h i-((i:ℤ)+1)*N); -211*N≤b∧b≤211*N∧(p i<8→h i≤37*N))∧
(d.count 0=2→200000000*h 0≤300000006*N)∧
∀i j,i<j→j<d.length→let x:ℤ:=(j-i:ℕ)
let y:=h j-h i
let u k:=h k-m (p k)
3*12500000*y+3*x*N≥25000000*x*N∧12*12500000*y+12*x*N≥12500000*(9*x-2)*N∧
((p j).testBit i=false→2000*y≥774*N+147*(u i+u j)∧(∀k,k=i∨k=j→5000*y≥2265*N+469*u k)∧
100000000*(3*y+15*(s.countP (fun w=>decide (w.idxOf j<w.idxOf i)):ℤ))+3*N≥700000000*N))∧((∀i j,i<j→j<d.length→(p j).testBit i=false→(∀k,(p j).testBit k=true→(p i).testBit k=true)→i<12→
12000000*(h j-h i)+12*N≥1000000*(4*N+3*(h i-m (p j)+(((List.range i).countP fun k=>(p i).testBit k&&decide (p j&&&p k=p j)):ℤ)*N)))∧
∀(n c j:ℕ),1≤j→j≤n→c<2^(n-1)→c∈d.drop n→n≤12→
let w:=j-(List.range n).countP c.testBit
1000000*(6*27345*h (j-1))≤1000000*(6*(20000*(j:ℤ)+60948)*N+6*7345*m c+27345*(if w<3 then 0 else 5*((w:ℤ)+3))*(s.countP (fun e=>decide (e.findIdx (fun i=>decide (n-1 ≤ i)) < r c e)):ℤ))+3*6*27345*N)
theorem lastSlot_eq (c : ℕ) (w : List ℕ) : lastSlot c w = Slots.last c.testBit w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    change (if (a::l).any c.testBit then lastSlot c l + 1 else 0) = _
    rw [ih,Slots.last]

theorem totalEq (s : List (List ℕ)) (f : List ℕ → ℤ) : (s.map f).sum = total s f := by
  induction s with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.sum_cons,total,ih]

set_option maxHeartbeats 2000000 in
theorem translate {d : List ℕ} {s : List (List ℕ)} (perm : s.Perm (orders d)) :
    inequalities d s ↔ Facts d := by
  unfold inequalities
  dsimp only
  simp only [lastSlot_eq, totalEq, Slots.perm_total perm, perm.length_eq, perm.countP_eq]
  constructor
  · rintro ⟨⟨a,b,f⟩,z,y⟩
    refine ⟨fun i p => ⟨(a i p).1,(a i p).2.1⟩,b,?_,⟨?_,?_,?_,?_,?_⟩,y⟩
    · intro j p u
      exact (a j p).2.2 (by simpa [List.getD,List.getElem?_eq_getElem p] using u)
    · intro i j p q
      exact ⟨(f i j p q).1,(f i j p q).2.1⟩
    · exact fun i j l => z i j l.1 l.2.1 l.2.2
    · exact fun i j l => ((f i j l.1 l.2.1).2.2 l.2.2).1
    · exact fun i j l => ((f i j l.1 l.2.1).2.2 l.2.2).2.1
    · exact fun i j l => ((f i j l.1 l.2.1).2.2 l.2.2).2.2
  · intro u
    refine ⟨⟨?_,u.first,?_⟩,?_,u.late⟩
    · intro i p
      refine ⟨(u.close i p).1,(u.close i p).2,fun h => u.early i p ?_⟩
      simpa [List.getD,List.getElem?_eq_getElem p] using h
    · intro i j p q
      obtain ⟨a,b⟩ := u.pair.distance i j p q
      refine ⟨a,b,fun e => ?_⟩
      have h : Parallel d i j := ⟨p,q,e⟩
      exact ⟨u.pair.two i j h,u.pair.one i j h,u.pair.slope i j h⟩
    · exact fun i j p q e => u.pair.nested i j ⟨p,q,e⟩
end Averages

section
namespace Bulk
open Tercio
variable {m : ℕ} {A : Table.System (m+1)} {D : A.Potential}
variable {x : Vec (Fin (m+1))} {cap : ℤ} {k h : Fin (m+1)}
variable {ks : List (Fin (m+1))}
def Wins (A : Table.System (m+1)) (x : Vec (Fin (m+1))) (cap : ℤ) :=
  ∀ w, List.Pairwise A.increasing w → cap ≤ A.run w x
def SafeOutside (D : A.Potential) (x : Vec (Fin (m+1))) (k h : Fin (m+1)) :=
  ∀ j, A.active k j = true → A.active h j = false → D.Safe x j
def Support (A : Table.System (m+1)) (x : Vec (Fin (m+1))) (k : Fin (m+1)) :=
  ∀ j, A.active k j = false → x.u j = 0 ∧ x.v j = 0
def removed (A : Table.System (m+1)) (h : Fin (m+1)) (x : Vec (Fin (m+1))) :
    Vec (Fin (m+1)) :=
  ⟨fun j => if A.active h j then 0 else x.u j, fun j => if A.active h j then 0 else x.v j⟩
theorem ready_removed (f : SafeOutside D x k h) : D.Ready k (removed A h x) := by
  intro j a
  cases b : A.active h j with
  | true => simp [Table.Potential.Safe,removed,b]
  | false => simpa [Table.Potential.Safe,removed,b] using f j a b
theorem restore (A : Table.System (m+1)) (h : Fin (m+1)) (x : Vec (Fin (m+1))) :
    (A.E h x).add (removed A h x) = x := by
  apply Vec.ext <;> funext j <;> cases b : A.active h j <;> simp [Table.E,removed,Vec.add,b]
theorem crossing (a : A.Later k h) :
    A.N k (A.E h x) = A.N h x ∧ A.T k (A.E h x) = A.T h x := by
  have act (j) (b : A.active h j = true) := a j b
  have cost (i j) : A.score k (A.E h x) i j = A.score h x i j := by
    cases b : A.active h j <;> simp [Table.score,Table.E,b,act]
  have count (i j) : A.count k (A.E h x) i j = A.count h x i j := by
    cases b : A.active h j <;> simp [Table.count,Table.E,b,act]
  have diag (i) : A.diag k (A.E h x) i = A.diag h x i := by
    cases b : A.active h i <;> simp [Table.diag,Table.E,b,act]
  have n : A.N k (A.E h x) = A.N h x := by
    apply Vec.ext <;> funext i
    · exact total_congr _ (count i)
    · exact congrArg₂ (· + ·) (diag i) (total_congr _ (cost i))
  refine ⟨n,?_⟩
  rw [Table.T,n,Table.T]
  have q : A.E k (A.E h x) = A.E h x := by
    apply Vec.ext <;> funext i <;> cases b : A.active h i <;> simp [Table.E,b,act]
  rw [q]
def Succeeds (A : Table.System (m+1)) (x : Vec (Fin (m+1))) (cap : ℤ)
    (k : Fin (m+1)) : Prop :=
  Wins A (A.N k x) 0 ∨ Wins A (A.T k x) cap
theorem lower (a : A.Later k h) (f : SafeOutside D x k h) (win : Succeeds A x cap h) :
    Succeeds A x cap k := by
  obtain ⟨n,t⟩ := crossing (x:=x) a
  have r := ready_removed f
  rcases win with g|g
  · left
    intro w b
    have e : A.N k x = (A.N h x).add (A.N k (removed A h x)) := by
      conv => lhs;rw [← restore A h x,A.N_add,n]
    rw [e,A.run_add]
    exact add_nonneg (g w b) (D.safe_run (D.safe_N r) w)
  · right
    intro w b
    have e : A.T k x = (A.T h x).add (A.T k (removed A h x)) := by
      conv => lhs;rw [← restore A h x,A.T_add,t]
    rw [e,A.run_add]
    exact le_add_of_le_of_nonneg (g w b) (D.safe_run (D.safe_T r) w)
theorem wins (a : A.Increasing) (v : cap ≤ x.v A.top)
    (g : ∀ k, Succeeds A x cap k) : Wins A x cap := by
  intro w
  induction w with
  | nil => exact fun _ => v
  | cons k ks ih =>
    intro s
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp s
    rcases g k with r|r
    · have l : ∀ j ∈ ks, A.Later k j := by
        intro j b i t
        exact a.mono _ _ _ (head j b).1 t
      rw [A.run_cons _ _ _ l]
      exact le_add_of_le_of_nonneg (ih tail) (r ks tail)
    · exact r ks tail
theorem cold (a : A.Increasing) (x : Vec (Fin (m+1))) (k : Fin (m+1)) :
    Support A (A.N k x) k ∧ Support A (A.T k x) k := by
  refine ⟨fun _ h => a.cold h x,?_⟩
  intro i h
  obtain ⟨b,c⟩ := a.cold h x
  simp only [Table.T,Vec.add,Table.E,h,b,c]
  simp
end Bulk
end

section
namespace Bulk
def span : Nat := 576
def scale : Nat := 2^176
def lift : Nat := 2^60
def word : Nat := scale * scale
def guard : Nat := 2^174
structure Row where
  height : Nat
  mat : Nat
  mask : Nat
  children : List Nat
  succ : List Nat
  r : Nat
  pay : Nat
def blank : Row := ⟨0,0,0,[],[],0,0⟩
structure Program where
  rows : List Row
  flat : Nat
  hints : Nat
def Program.atR (p : Program) (i : Nat) : Row := p.rows.getD i blank
def field (x : Nat) := x % scale
def credit (x : Nat) := x / scale % scale
def Program.overflow (p : Program) (x : Nat) : Bool :=
  x &&& (p.flat * ((2^77-1)+(2^142-1)*scale)) != x
def Program.bad (p : Program) (x : Nat) : Nat :=
  let slots := p.flat * (scale-1)
  let high := p.flat * guard
  let debit := (x &&& slots) * lift
  let gain := (x &&& (slots * scale)) >>> 176
  high - ((high + gain - debit) &&& high)
def Program.sum (p : Program) (x : Nat) : List Nat → Nat
  | [] => 0
  | i :: js =>
    let r := p.atR i
    ((x >>> r.height) % word)*r.mat + p.sum x js
def Program.delta (p : Program) (x : Nat) (r : Row) : Nat :=
  p.sum x r.children &&& (p.flat * (word-1))
def Program.shift (p : Program) (x : Nat) (r : Row) (full : Bool) : Nat :=
  if full then p.delta x r + (x &&& ((r.mask >>> 174) * (word-1))) else p.delta x r
def last (x c : Nat) (r : Row) : Bool :=
  let cell := x >>> r.height
  let v := field cell
  let deficit := v*lift - (credit cell + r.pay*v)
  let b := v*r.r
  let n := (deficit+b-1)/b
  (deficit == 0) || (decide (0 < b) &&
    decide (n*deficit ≤ c+(n*(n-1)/2)*b))
def bypass (m : Nat) : List Nat → Bool
  | [] => false
  | a::l => (m &&& a == m) || bypass m l
def Program.pick (p : Program) (i : Nat) : Bool := ((p.hints >>> i) % 2) == 1
abbrev Again := List Nat → Nat → Nat → Nat → Nat
def Program.visit (p : Program) (descend : Again) (x cap m c : Nat) : List Nat → Nat → Nat
  | [], t => t
  | i :: js, t =>
    let r := p.atR i
    let bad := m &&& r.mask
    let res :=
      if bad == 0 || bypass bad r.succ then t
      else if r.succ.isEmpty then (if last x c r then t else 0)
      else
        let full := p.pick t
        descend r.children (p.shift x r full) (if full then cap else 0) (t+1)
    if res == 0 then 0 else p.visit descend x cap m c js res
def Program.run (p : Program) : Nat → Again
  | 0 => fun _ _ _ _ => 0
  | h+1 => fun ks x cap t =>
    let goal := field x * lift + cap
    if p.overflow x || decide (credit x < goal) then 0
    else
      let m := p.bad x
      if m == 0 then t
      else p.visit (p.run h) x cap m (credit x - goal) ks t
def Program.valid (p : Program) (fuel x : Nat) : Bool :=
  0 < p.run fuel (List.range p.rows.length) x 1 1
end Bulk
end

section
namespace Bulk
def radix : ℕ := 2^span
def pack {α : Type} : List α → (α → ℕ) → ℕ
  | [], _ => 0
  | a::l, f => f a + radix * pack l f
variable {α : Type} {s : List α} {f g : α → ℕ}
theorem radix_pos : 0 < radix := by decide +kernel
theorem pack_congr (e : ∀ i ∈ s, f i = g i) : pack s f = pack s g := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    rw [pack,pack,e a (by simp),ih (fun i h => e i (by simp [h]))]
theorem pack_zero (s : List α) : pack s (fun _ => 0) = 0 := by
  induction s <;> simp [pack, *]
theorem pack_add (s : List α) (f g : α → ℕ) :
    pack s f + pack s g = pack s (fun i => f i + g i) := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    rw [pack,pack,pack,← ih];ring
theorem pack_sub (h : ∀ i ∈ s, g i ≤ f i) :
    pack s f - pack s g = pack s (fun i => f i - g i) := by
  have a : pack s (fun i => f i - g i) + pack s g = pack s f := by
    rw [pack_add];exact pack_congr (fun i h' => Nat.sub_add_cancel (h i h'))
  omega
theorem pack_mul (s : List α) (f : α → ℕ) (b : ℕ) :
    pack s f * b = pack s (fun i => f i * b) := by
  induction s with
  | nil => simp [pack]
  | cons a l ih =>
    rw [pack,pack,← ih];ring
theorem mul_pack (b : ℕ) (s : List α) (f : α → ℕ) :
    b * pack s f = pack s (fun i => b * f i) := by
  rw [Nat.mul_comm,pack_mul]
  exact pack_congr (fun _ _ => Nat.mul_comm _ _)
theorem pack_bits {x y a b : ℕ} (u : a < radix) (v : b < radix) :
    ((a + radix*x) &&& (b + radix*y)) = (a &&& b) + radix*(x &&& y) := by
  have dx : (a + radix*x)/radix = x := by rw [Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt u,zero_add]
  have dy : (b + radix*y)/radix = y := by rw [Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt v,zero_add]
  symm
  refine ((Nat.div_mod_unique (a:=(a+radix*x) &&& (b+radix*y))
    (d:=x &&& y) (c:=a &&& b) radix_pos).mp ?_).1
  constructor
  · unfold radix at dx dy ⊢
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,dx,dy]
  · change _ % 2^span = _
    rw [Nat.and_mod_two_pow]
    change ((a+radix*x)%radix &&& (b+radix*y)%radix) = _
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v]
theorem pack_and (u : ∀ i ∈ s, f i < radix) (v : ∀ i ∈ s, g i < radix) :
    (pack s f &&& pack s g) = pack s (fun i => f i &&& g i) := by
  induction s with
  | nil => simp [pack]
  | cons a l ih =>
    rw [pack,pack,pack,pack_bits (u a (by simp)) (v a (by simp))]
    rw [ih (fun i h => u _ (by simp [h])) (fun i h => v _ (by simp [h]))]
theorem lane (u : ∀ i ∈ s, f i < radix) {j : ℕ} (h : j < s.length) :
    (pack s f >>> (span * j)) % radix = f s[j] := by
  induction s generalizing j with
  | nil => simp at h
  | cons a l ih =>
    have w := u a (by simp)
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.shiftRight_zero,pack,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt w,List.getElem_cons_zero]
    | succ j =>
      have p : j < l.length := by simpa using h
      rw [List.getElem_cons_succ,← ih (fun i b => u _ (by simp [b])) p]
      rw [Nat.mul_succ,Nat.add_comm,Nat.shiftRight_add]
      have z : pack (a::l) f >>> span = pack l f := by
        rw [Nat.shiftRight_eq_div_pow]
        change (f a + radix*pack l f)/radix = _
        rw [Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt w,zero_add]
      rw [z]
abbrev Axis (m : ℕ) := Fin (m+1)
def slots (m : ℕ) := (List.finRange (m+1)).reverse
def offset {m : ℕ} (i : Axis m) := span * (m-i.val)
theorem every {m : ℕ} (i : Axis m) : i ∈ slots m := by simp [slots]
theorem arrived {m} {f : Axis m → ℕ} (u : ∀ i, f i < radix) (j : Axis m) :
    (pack (slots m) f >>> offset j) % radix = f j := by
  have p : m-j.val < (slots m).length := by simp [slots]
  rw [offset,lane (fun i _ => u i) p]
  apply congrArg f
  apply Fin.ext
  simp only [slots,List.getElem_reverse,List.getElem_finRange, Fin.val_cast,List.length_finRange]
  omega
end Bulk
end

section
namespace Bulk
def pair (u v : ℕ) := u + scale*v
theorem scale_pos : 0 < scale := by decide +kernel
theorem guard_pos : 0 < guard := by decide +kernel
theorem guard_scale : guard < scale := by decide +kernel
theorem word_fit : word < radix := by decide +kernel
theorem scale_fit : scale < radix := by decide +kernel
theorem guard_fit : guard < radix := guard_scale.trans scale_fit
def tight : ℕ := pair (2^77-1) (2^142-1)
theorem low_ok : 2^77 ≤ scale := by decide +kernel
theorem high_ok : 2^142 ≤ scale := by decide +kernel
theorem tight_fit : tight < radix := by decide +kernel
theorem split_and {r : ℕ} {x y a b : ℕ} (u : a < (2^r)) (v : b < (2^r)) :
    ((a + (2^r)*x) &&& (b + (2^r)*y)) = (a &&& b) + (2^r)*(x &&& y) := by
  have dx : (a + (2^r)*x)/(2^r) = x := by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt u,zero_add]
  have dy : (b + (2^r)*y)/(2^r) = y := by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt v,zero_add]
  symm
  refine ((Nat.div_mod_unique (a:=(a+(2^r)*x) &&& (b+(2^r)*y))
    (d:=x &&& y) (c:=a &&& b) (Nat.two_pow_pos _)).mp ?_).1
  constructor
  · rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,dx,dy]
  · rw [Nat.and_mod_two_pow]
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v]
variable {u v a b x y : ℕ}
theorem pair_spec (a : u < scale) :
    pair u v % scale = u ∧ pair u v / scale = v := by
  rw [pair,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ scale_pos,
    Nat.div_eq_of_lt a,Nat.mod_eq_of_lt a,zero_add]
  exact ⟨rfl,rfl⟩
theorem pair_small (a : u < scale) (b : v < scale) : pair u v < word := by
  apply (Nat.div_lt_iff_lt_mul scale_pos).mp
  rw [(pair_spec a).2]
  exact b
theorem pair_bound (a : u < scale) (b : v < scale) : pair u v < radix :=
  (pair_small a b).trans word_fit
theorem pair_and (a : u < scale) (b : x < scale) :
    (pair u v &&& pair x y) = pair (u &&& x) (v &&& y) :=
  split_and a b
theorem fst_and (a : u < scale) : (pair u v &&& (scale-1)) = u := by
  rw [show (scale-1) = pair (scale-1) 0 by simp [pair],
    pair_and a (Nat.sub_lt scale_pos (by decide)),Nat.and_zero]
  have e : (u &&& (scale-1)) = u := by
    unfold scale
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt a
  rw [e];simp [pair]
theorem snd_and (a : u < scale) (b : v < scale) :
    (pair u v &&& ((scale-1)*scale)) = v*scale := by
  rw [show (scale-1)*scale = pair 0 (scale-1) by simp [pair,Nat.mul_comm],
      pair_and a scale_pos,Nat.and_zero]
  have e : (v &&& (scale-1)) = v := by
    unfold scale
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt b
  rw [e];simp [pair,Nat.mul_comm]
theorem fit_pair (a : u < scale) (e : (pair u v &&& tight) = pair u v) :
    u < 2^77 ∧ v < 2^142 := by
  have g : 2^77-1 < scale := by decide +kernel
  rw [tight,pair_and a g] at e
  have q : u &&& (2^77-1) < scale := Nat.lt_of_le_of_lt Nat.and_le_left a
  have f := congrArg (· % scale) e
  have r := congrArg (· / scale) e
  rw [(pair_spec q).1,(pair_spec a).1] at f
  rw [(pair_spec q).2,(pair_spec a).2] at r
  constructor
  · rw [← f]
    exact lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
  · rw [← r]
    exact lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
def indicator (u v : ℕ) := if v < u * lift then guard else 0
theorem flag (a : u*lift < guard) (b : v < guard) :
    guard - ((guard+v-u*lift) &&& guard) = indicator u v := by
  unfold indicator
  by_cases q : v < u*lift
  · have g : guard+v-u*lift < guard := by omega
    rw [if_pos q]
    have w : (guard+v-u*lift) &&& guard = 0 := by
      have t := split_and (r:=174) (x:=0) (y:=1) g guard_pos
      simpa [guard] using t
    rw [w,Nat.sub_zero]
  · have g : v-u*lift < guard := Nat.lt_of_le_of_lt (Nat.sub_le _ _) b
    rw [if_neg q,show guard+v-u*lift = v-u*lift + guard*1 by omega]
    have w := split_and (r:=174) (x:=1) (y:=1) g guard_pos
    have e : (v-u*lift + guard*1) &&& guard = guard := by
      simpa [guard,Nat.and_self] using w
    rw [e,Nat.sub_self]
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {i j : Axis m}
def unitLine (m : ℕ) : ℕ := pack (slots m) (fun _ => 1)
structure Batch (m : ℕ) where
  u : Axis m → ℕ
  q : Axis m → ℕ
namespace Batch
variable {z : Batch m}
def laneAt (z : Batch m) (j : Axis m) := pair (z.u j) (z.q j)
def raw (z : Batch m) := pack (slots m) z.laneAt
def Small (z : Batch m) := ∀ j, z.u j < scale ∧ z.q j < scale
def Tight (z : Batch m) := ∀ j, z.u j < 2^77 ∧ z.q j < 2^142
theorem Tight.small (h : z.Tight) : z.Small :=
  fun i => ⟨lt_of_lt_of_le (h i).1 low_ok,lt_of_lt_of_le (h i).2 high_ok⟩
theorem Small.lo (h : z.Small) (i : Axis m) : z.laneAt i < word :=
  pair_small (h i).1 (h i).2
theorem Small.fit (h : z.Small) (i : Axis m) : z.laneAt i < radix :=
  (h.lo i).trans word_fit
theorem Small.digit (h : z.Small) (i : Axis m) : (z.raw >>> offset i) % word = z.laneAt i := by
  have d : word ∣ radix := ⟨2^224,by decide +kernel⟩
  rw [← Nat.mod_mod_of_dvd _ d,raw,arrived h.fit,Nat.mod_eq_of_lt (h.lo i)]
theorem Small.read (h : z.Small) (i : Axis m) :
    field (z.raw >>> offset i) = z.u i ∧ credit (z.raw >>> offset i) = z.q i := by
  have a := h.digit i
  have s := pair_spec (v:=z.q i) (h i).1
  unfold field credit
  unfold word at a
  exact ⟨by rw [← Nat.mod_mul_right_mod _ _ scale,a];exact s.1,
     by rw [← Nat.mod_mul_right_div_self _ _ scale,a]; exact s.2⟩
theorem Small.tighten (h : z.Small) (e : p.flat = unitLine m)
    (ok : p.overflow z.raw = false) : z.Tight := by
  have w : (z.raw &&& (p.flat * tight)) = z.raw := by
    simpa [Program.overflow,tight,pair,Nat.mul_comm] using ok
  rw [e,unitLine,pack_mul,raw] at w
  simp only [one_mul] at w
  rw [pack_and (fun j _ => h.fit j) (fun _ _ => tight_fit)] at w
  intro i
  have u := congrArg (fun x => (x >>> offset i) % radix) w
  have g : ∀ j, z.laneAt j &&& tight < radix :=
    fun j => Nat.lt_of_le_of_lt Nat.and_le_left (h.fit j)
  rw [arrived g,arrived h.fit] at u
  exact fit_pair (h i).1 u
theorem Tight.debit (a : z.Tight) (j : Axis m) : z.u j * lift < guard :=
  (Nat.mul_le_mul_right lift (a j).1.le).trans_lt (by decide +kernel)
theorem Tight.credit (a : z.Tight) (j : Axis m) : z.q j < guard :=
  (a j).2.trans_le (by decide +kernel)
theorem Tight.bad (a : z.Tight) (e : p.flat = unitLine m) :
    p.bad z.raw = pack (slots m) (fun j => indicator (z.u j) (z.q j)) := by
  let slotsN := p.flat * (scale-1)
  have ss : slotsN = pack (slots m) (fun _ => scale-1) := by
    unfold slotsN
    rw [e,unitLine,pack_mul]
    simp
  have d : (z.raw &&& slotsN) * lift = pack (slots m) (fun j => z.u j * lift) := by
    rw [ss,raw,pack_and (fun j _ => a.small.fit j) (fun _ _ => by exact (Nat.sub_le _ _).trans_lt scale_fit),pack_mul]
    apply pack_congr
    intro i _
    rw [laneAt,fst_and (a.small i).1]
  have v : (z.raw &&& (slotsN*scale)) >>> 176 = pack (slots m) z.q := by
    rw [ss,pack_mul,raw,pack_and (fun j _ => a.small.fit j) (fun _ _ => by decide +kernel)]
    have w : pack (slots m) (fun i => z.laneAt i &&& ((scale-1)*scale)) =
        pack (slots m) z.q * scale := by
      rw [pack_mul]
      exact pack_congr (fun i _ => snd_and (a.small i).1 (a.small i).2)
    rw [w,Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel _ scale_pos
  have g : p.flat * guard = pack (slots m) (fun _ => guard) := by
    rw [e,unitLine,pack_mul]
    simp
  unfold Program.bad
  dsimp only
  rw [v,d,g,pack_add,pack_sub (fun i _ => (a.debit i).le.trans (Nat.le_add_right _ _))]
  have bound (i : Axis m) : guard + z.q i - z.u i*lift < radix := by
    refine (Nat.sub_le _ _).trans_lt ?_
    exact (Nat.add_lt_add_left (a.credit i) _).trans_le (by decide +kernel)
  rw [pack_and (fun i _ => bound i) (fun _ _ => guard_fit),pack_sub (fun _ _ => Nat.and_le_right)]
  exact pack_congr (fun i _ => flag (a.debit i) (a.credit i))
end Batch
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {i j : Axis m}
def accum {α : Type} : List α → (α → ℕ) → ℕ
  | [], _ => 0
  | i::s, f => f i + accum s f
theorem accum_bound {s : List (Axis m)} {f : Axis m → ℕ} {a : ℕ}
    (h : ∀ j ∈ s, f j ≤ a) : accum s f ≤ s.length * a := by
  induction s with
  | nil => simp [accum]
  | cons j l ih =>
    rw [accum,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun i h' => h i (by simp [h']))) (h j (by simp))
theorem accum_int {s : List (Axis m)} {f : Axis m → ℕ} {g : Axis m → ℤ}
    (h : ∀ j ∈ s, (f j:ℤ) = g j) : (accum s f:ℤ) = total s g := by
  induction s with
  | nil => rfl
  | cons j l ih =>
    rw [accum,total,Int.natCast_add,h j (by simp),ih (fun i h' => h i (by simp [h']))]
abbrev Matrix (m : ℕ) := Axis m → Batch m
def dot (a : Matrix m) (z : Batch m) (s : List (Axis m)) : Batch m :=
  ⟨fun i => accum s (fun j => z.u j * (a j).u i),
   fun i => accum s (fun j => z.u j * (a j).q i + z.q j * (a j).u i)⟩
def spill (a : Matrix m) (z : Batch m) (s : List (Axis m)) (i : Axis m) :=
  accum s (fun j => z.q j * (a j).q i)
def wide (a : Matrix m) (z : Batch m) (s : List (Axis m)) (i : Axis m) :=
  (dot a z s).laneAt i + word * spill a z s i
structure Window (p : Program) (a : Matrix m) (s : List (Axis m)) : Prop where
  loc : ∀ j ∈ s, (p.atR j.val).height = offset j
  op : ∀ j ∈ s, (p.atR j.val).mat = (a j).raw
  size : s.length ≤ 128
  counts : ∀ j ∈ s, ∀ i, (a j).u i ≤ 2^20
  costs : ∀ j ∈ s, ∀ i, (a j).q i ≤ 2^70
namespace Window
variable {a : Matrix m} {z : Batch m} {s : List (Axis m)}
variable (w : Window p a s)
include w
theorem safe (b : z.Tight) (i : Axis m) :
    (dot a z s).u i < 2^171 ∧ (dot a z s).q i < 2^171 ∧ wide a z s i < radix := by
  have u : (dot a z s).u i ≤ 128*(2^77*2^20) :=
    (accum_bound (f:=fun j => z.u j*(a j).u i) (s:=s)
      (fun j h => Nat.mul_le_mul (b j).1.le (w.counts j h i))).trans
        (Nat.mul_le_mul_right _ w.size)
  have q : (dot a z s).q i ≤ 128*(2^77*2^70+2^142*2^20) :=
    (accum_bound (f:=fun j => z.u j*(a j).q i+z.q j*(a j).u i) (s:=s)
      (fun j h => Nat.add_le_add (Nat.mul_le_mul (b j).1.le (w.costs j h i))
        (Nat.mul_le_mul (b j).2.le (w.counts j h i)))).trans (Nat.mul_le_mul_right _ w.size)
  have r : spill a z s i ≤ 128*(2^142*2^70) :=
    (accum_bound (f:=fun j => z.q j*(a j).q i) (s:=s)
      (fun j h => Nat.mul_le_mul (b j).2.le (w.costs j h i))).trans
        (Nat.mul_le_mul_right _ w.size)
  exact ⟨u.trans_lt (by decide +kernel),q.trans_lt (by decide +kernel),
    (Nat.add_le_add (Nat.add_le_add u (Nat.mul_le_mul_left scale q))
       (Nat.mul_le_mul_left word r)).trans_lt (by decide +kernel)⟩
theorem short (b : z.Tight) : (dot a z s).Small := by
  have e : 2^171 < scale := by decide +kernel
  exact fun j => ⟨(w.safe b j).1.trans e,(w.safe b j).2.1.trans e⟩
theorem sum (b : z.Small) :
    p.sum z.raw (s.map Fin.val) = pack (slots m) (wide a z s) := by
  induction s with
  | nil =>
    rw [List.map_nil,Program.sum,← pack_zero (slots m)]
    exact pack_congr (fun i _ => by simp [wide,spill,dot,accum,Batch.laneAt,pair])
  | cons j s ih =>
    have t : Window p a s :=
      ⟨fun i h => w.loc _ (by simp [h]),fun i h => w.op _ (by simp [h]),
        (Nat.le_succ _).trans w.size,fun i h => w.counts _ (by simp [h]),
        fun i h => w.costs _ (by simp [h])⟩
    rw [List.map_cons,Program.sum,w.loc j (by simp),w.op j (by simp),b.digit,ih t,
      Batch.raw,mul_pack,pack_add]
    apply pack_congr
    intro i _
    simp only [wide,dot,spill,accum,Batch.laneAt,pair,word]
    ring
theorem delta (b : z.Tight) (u : p.flat = unitLine m) (r : Row)
    (v : r.children = s.map Fin.val) : p.delta z.raw r = (dot a z s).raw := by
  rw [Program.delta,v,w.sum b.small,u,unitLine,pack_mul]
  simp only [one_mul]
  rw [pack_and (fun i _ => (w.safe b i).2.2) (fun _ _ => (Nat.sub_le _ _).trans_lt word_fit)]
  apply pack_congr
  intro i _
  have g : ∀ t, t &&& (word-1) = t % word := by
    intro t
    rw [show word = 2^352 by decide +kernel,Nat.and_two_pow_sub_one_eq_mod]
  rw [g,wide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((w.short b).lo i)]
end Window
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {i j : Axis m}
def marker (f : Axis m → Bool) : ℕ := pack (slots m) (fun j => if f j then guard else 0)
def dotAt (i : Axis m) (x : ℕ) := (x >>> offset i) % radix
theorem dotAt_and (i : Axis m) (x y : ℕ) :
    dotAt i (x &&& y) = (dotAt i x &&& dotAt i y) := by
  simp only [dotAt,radix,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
theorem dotAt_zero (i : Axis m) : dotAt i 0 = 0 := by simp [dotAt]
theorem dotAt_mark (i : Axis m) (f : Axis m → Bool) :
    dotAt i (marker f) = if f i then guard else 0 := by
  unfold dotAt marker
  exact arrived (fun _ => by split; exact guard_fit; exact radix_pos) _
theorem dotAt_bad {z : Batch m} (t : z.Tight) (e : p.flat = unitLine m) (j : Axis m) :
    dotAt j (p.bad z.raw) = indicator (z.u j) (z.q j) := by
  rw [t.bad e,dotAt]
  exact arrived (fun _ => by unfold indicator;split;exact guard_fit;exact radix_pos) j
variable {f g : Axis m → Bool} {z : Batch m}
theorem clear_bad (t : z.Tight) (e : p.flat = unitLine m) (m0 : p.bad z.raw = 0) :
    ∀ j, z.u j * lift ≤ z.q j := by
  intro j
  have v := dotAt_bad t e j
  rw [m0,dotAt_zero,indicator] at v
  by_contra q
  exact guard_pos.ne (by rwa [if_pos (not_le.mp q)] at v)
theorem clear_mark (t : z.Tight) (e : p.flat = unitLine m)
    (m0 : (p.bad z.raw &&& marker f) = 0) :
    ∀ j, f j = true → z.u j * lift ≤ z.q j := by
  intro j b
  have v := congrArg (dotAt j) m0
  rw [dotAt_zero,dotAt_and,dotAt_mark,dotAt_bad t e,indicator,b,if_pos rfl] at v
  by_contra q
  rw [if_pos (not_le.mp q),Nat.and_self] at v
  exact guard_pos.ne' v
theorem clear_diff (t : z.Tight) (e : p.flat = unitLine m)
    (m0 : ((p.bad z.raw &&& marker f) &&& marker g) = (p.bad z.raw &&& marker f)) :
    ∀ j, f j = true → g j = false → z.u j * lift ≤ z.q j := by
  intro j b h
  have v := congrArg (dotAt j) m0
  simp only [dotAt_and,dotAt_mark,dotAt_bad t e,b,h,ite_true,
    Bool.false_eq_true,ite_false,Nat.and_zero] at v
  by_contra q
  rw [indicator,if_pos (not_le.mp q),Nat.and_self] at v
  exact guard_pos.ne v
def part (z : Batch m) (f : Axis m → Bool) : Batch m :=
  ⟨fun i => if f i then z.u i else 0,fun i => if f i then z.q i else 0⟩
theorem portion (a : z.Small) (f : Axis m → Bool) :
    (z.raw &&& ((marker f >>> 174)*(word-1))) = (part z f).raw := by
  have w : (marker f >>> 174) = pack (slots m) (fun i => if f i then 1 else 0) := by
    have d : marker f = pack (slots m) (fun i => if f i then 1 else 0)*guard := by
      rw [marker,pack_mul]
      exact pack_congr (fun _ _ => by split <;> simp)
    rw [d,Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel _ guard_pos
  rw [w,pack_mul,Batch.raw,pack_and (fun i _ => a.fit i)
      (fun i _ => by split <;> simp only [one_mul,zero_mul]
                     · exact (Nat.sub_le _ _).trans_lt word_fit
                     · exact radix_pos)]
  apply pack_congr
  intro i _
  cases b : f i with
  | false => simp [part,Batch.laneAt,pair,b]
  | true =>
    have v : ∀ t, t &&& (word-1) = t % word := by
      intro t
      rw [show word = 2^352 by decide +kernel,Nat.and_two_pow_sub_one_eq_mod]
    simp only [ite_true,one_mul,v,Nat.mod_eq_of_lt (a.lo i)]
    simp [part,Batch.laneAt,b]
def overlaid (a : Matrix m) (z : Batch m) (s : List (Axis m)) (f : Axis m → Bool)
    (full : Bool) : Batch m :=
  if full then
    ⟨fun i => (dot a z s).u i + (part z f).u i,fun i => (dot a z s).q i + (part z f).q i⟩
  else dot a z s
namespace Window
variable {a : Matrix m} {s : List (Axis m)}
variable (w : Window p a s)
include w
theorem padding (b : z.Tight) (f : Axis m → Bool) (x : Bool) :
    (overlaid a z s f x).Small := by
  cases x with
  | false => exact w.short b
  | true =>
    intro i
    have r := w.safe b i
    have c := b i
    have u : (part z f).u i < 2^77 := by
      rw [part];dsimp;split;exact c.1;decide
    have v : (part z f).q i < 2^142 := by
      rw [part];dsimp;split;exact c.2;decide
    exact ⟨(Nat.add_lt_add r.1 u).trans_le (by decide +kernel),
     (Nat.add_lt_add r.2.1 v).trans_le (by decide +kernel)⟩
theorem overlay (b : z.Tight) (u : p.flat = unitLine m) (r : Row)
    (v : r.children = s.map Fin.val) (e : r.mask = marker f) (full : Bool) :
    p.shift z.raw r full = (overlaid a z s f full).raw := by
  rw [Program.shift,w.delta b u r v,e,portion b.small]
  cases full with
  | false => rfl
  | true =>
    simp only [ite_true,overlaid,Batch.raw,pack_add]
    apply pack_congr
    intro i _
    simp only [Batch.laneAt,pair]
    ring
end Window
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {A : Table.System (m+1)} {D : A.Potential}
variable {x : Vec (Fin (m+1))} {cap : ℤ} {k h : Fin (m+1)}
variable {ks : List (Fin (m+1))}
def Catches (D : A.Potential) (x : Vec (Fin (m+1))) (ks : List (Fin (m+1))) :=
  ∀ k, D.Ready k x ∨ ∃ h ∈ ks, A.Later k h ∧ SafeOutside D x k h
def Justified (D : A.Potential) (x : Vec (Fin (m+1))) (cap : ℤ)
    (ks : List (Fin (m+1))) (k : Fin (m+1)) :=
  D.Ready k x ∨ Succeeds A x cap k ∨ ∃ h ∈ ks, k.val < h.val ∧ A.Later k h ∧ SafeOutside D x k h
theorem descent (a : ∀ k ∈ ks, Justified D x cap ks k) (k) (u : k ∈ ks) :
    Succeeds A x cap k := by
  rcases a k u with p|p|⟨h,f,l,r,v⟩
  · exact .inl (fun w _ => D.safe_run (D.safe_N p) w)
  · exact p
  exact lower r v (descent a h f)
termination_by m - k.val
decreasing_by omega
theorem reduce (a : A.Increasing) (b : cap ≤ x.v A.top)
    (g : ∀ k ∈ ks, Justified D x cap ks k) (q : Catches D x ks) : Wins A x cap := by
  apply wins a b
  intro k
  rcases q k with t | ⟨h,r,f,w⟩
  · exact .inl (fun z _ => D.safe_run (D.safe_N t) z)
  exact lower f w (descent g h r)
open Insert Insert.Census Cover
variable {P : Plan m}
theorem unionLegal {d : Word} {u v : ℕ} (a : Legal d u) (b : Legal d v) :
    Legal d (u ||| v) := by
  refine ⟨?_,?_⟩
  · apply Nat.or_lt_two_pow a.1 b.1
  intro i hi hu j hj
  rw [Nat.testBit_or,Bool.or_eq_true] at hu
  rw [Nat.testBit_or,Bool.or_eq_true]
  rcases hu with h|h
  · exact ⟨(a.2 i hi h j hj).1,.inl (a.2 i hi h j hj).2⟩
  exact ⟨(b.2 i hi h j hj).1,.inr (b.2 i hi h j hj).2⟩
theorem union_key (a : P.Valid) (legal : ∀ j, Legal P.codes (P.mask j))
    (k h : State m) :
    ∃ t, ∀ j, P.table.active t j = true ↔ P.table.active k j = true ∧ P.table.active h j = true := by
  obtain ⟨t,e⟩ := a.present _ (legal_mem (unionLegal (legal k) (legal h)))
      (.inr ⟨k,fun i b => by simp [Nat.testBit_or,b]⟩)
  refine ⟨t,fun j => ?_⟩
  rw [a.enabled,a.enabled,a.enabled,e]
  simp only [InMask,Nat.testBit_or,Bool.or_eq_true]
  exact ⟨fun f => ⟨fun i b => f i (.inl b),fun i b => f i (.inr b)⟩,
    fun f i z => z.elim (f.1 i) (f.2 i)⟩
theorem active_last (a : P.Valid) {j : State m} (v : P.table.active P.table.top j = true) :
    j = P.table.top :=
  a.unique _ _ (InMask.antisymm (a.bounded j) ((a.enabled _ _).mp v))
theorem catch_all {D : P.table.Potential} (a : P.Valid)
    (has : ∀ k, k ≠ P.table.top → k ∈ ks) (s : D.Safe x P.table.top) : Catches D x ks := by
  intro k
  by_cases b : k = P.table.top
  · subst k
    exact .inl (fun j u => by rw [active_last a u]; exact s)
  exact .inr ⟨k,has k b,P.table.later_refl k,fun j t e => by rw [t] at e;contradiction⟩
theorem catch_above {D : P.table.Potential} (a : P.Valid) (legal : ∀ j, Legal P.codes (P.mask j))
    (has : ∀ h, P.table.active k h = true → h ≠ P.table.top → h ∈ ks)
    (supp : Support P.table x k) (s : D.Safe x P.table.top) : Catches D x ks := by
  intro h
  obtain ⟨t,g⟩ := union_key a legal k h
  have cold (j) (b : P.table.active k j = false) : D.Safe x j := by
    obtain ⟨u,v⟩ := supp j b
    simp [Table.Potential.Safe,u,v]
  by_cases e : t = P.table.top
  · subst t
    left
    intro j q
    cases b : P.table.active k j with
    | false => exact cold j b
    | true =>
      rw [active_last a ((g j).mpr ⟨b,q⟩)]
      exact s
  right
  have rt : P.table.active t t = true := (a.enabled _ _).mpr (InMask.refl _)
  refine ⟨t,has t ((g t).mp rt).1 e,fun j u => ((g j).mp u).2,?_⟩
  intro j u v
  apply cold
  cases b : P.table.active k j with
  | false => rfl
  | true => rw [(g j).mpr ⟨b,u⟩] at v; contradiction
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {A : Table.System (m+1)} {D : A.Potential}
variable {x : Vec (Fin (m+1))} {cap : ℤ} {k h : Fin (m+1)}
variable {ks : List (Fin (m+1))}
structure Tip (A : Table.System (m+1)) (k : Fin (m+1)) : Prop where
  inc : A.Increasing
  fin : A.Terminal
  nd : A.states.Nodup
  proper : k ≠ A.top
  self : A.active k k = true
  above : ∀ j, A.active k j = true → j = k ∨ j = A.top
  edge : A.up k A.top = true
  count : A.e k A.top = 1
theorem single {α : Type} {s : List α} {k : α} (d : s.Nodup) (b : k ∈ s)
    (f : α → ℤ) (g : ∀ j, j ≠ k → f j = 0) : total s f = f k := by
  induction s with
  | nil => contradiction
  | cons j l ih =>
    rw [List.nodup_cons] at d
    rw [total]
    by_cases h : j = k
    · subst j
      have u : ∀ i ∈ l, f i = 0 := fun i m => g i (fun r => d.1 (r ▸ m))
      suffices v : total l f = 0 by rw [v,add_zero]
      clear b d ih
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [total,u i (by simp),zero_add,ih (fun t h => u _ (by simp [h]))]
    rw [g j h,zero_add]
    exact ih d.2 ((List.mem_cons.mp b).resolve_left (Ne.symm h))
def Isolated (A : Table.System (m+1)) (x : Vec (Fin (m+1))) (k : Fin (m+1)) :=
  ∀ j, j ≠ k → j ≠ A.top → x.u j = 0 ∧ x.v j = 0
def gain (A : Table.System (m+1)) (x : Vec (Fin (m+1))) (k : Fin (m+1)) :=
  x.v k + (A.rate k + A.cost k A.top)*x.u k
namespace Tip
variable (f : Tip A k)
include f
theorem zero_off (s : Isolated A x k) (h j : Fin (m+1)) (p : j ≠ A.top) :
    (A.T h x).u j = (A.E h x).u j ∧
    (A.T h x).v j = (A.E h x).v j + A.diag h x j := by
  have cold (i) : A.count h x j i = 0 ∧ A.score h x j i = 0 := by
    by_cases u : i = A.top
    · subst i
      simp [Table.count,Table.score,f.fin.last]
    by_cases v : i = k
    · subst i
      have q : A.up k j = false := by
        cases b : A.up k j with
        | false => rfl
        | true =>
          have a := (f.above j (f.inc.move k j b)).resolve_right p
          rw [a] at b
          exact (Nat.lt_irrefl _ (A.rise k k b)).elim
      simp [Table.count,Table.score,q]
    obtain ⟨a,b⟩ := s i v u
    simp [Table.count,Table.score,a,b]
  have z := total_zero A.states (fun i => (cold i).1)
  have w := total_zero A.states (fun i => (cold i).2)
  simp [Table.T,Vec.add,Table.N,z,w]
theorem keep (s : Isolated A x k) (h : Fin (m+1)) : Isolated A (A.T h x) k := by
  intro j u v
  obtain ⟨a,b⟩ := f.zero_off s h j v
  obtain ⟨c,d⟩ := s j u v
  rw [a,b]
  simp [Table.E,Table.diag,c,d]
theorem final_step (s : Isolated A x k) (h : Fin (m+1)) :
    (A.T h x).v A.top = x.v A.top + (if A.active h k then gain A x k else 0) := by
  have only : ∀ i, i ≠ k → A.score h x A.top i = 0 := by
    intro i p
    by_cases b : i = A.top
    · subst i
      simp [Table.score,f.fin.last]
    obtain ⟨a,c⟩ := s i p b
    simp [Table.score,a,c]
  have q := single f.nd (f.inc.has k) _ only
  simp only [Table.T,Vec.add,Table.E,Table.N,Table.diag,A.top_active,ite_true,f.fin.free,
    zero_mul,zero_add,q,Table.score,f.edge,Bool.and_true,gain]
  cases A.active h k <;> simp [f.count,add_mul,add_assoc]
theorem eval (s : Isolated A x k) (w : List (Fin (m+1))) :
    ∃ t : ℕ, 2 * A.run w x = 2*x.v A.top +
      2*(t:ℤ)*gain A x k + (t:ℤ)*(t-1)*(A.rate k*x.u k) := by
  induction w generalizing x with
  | nil =>
    exact ⟨0,by simp [Table.run]⟩
  | cons i w ih =>
    obtain ⟨t,a⟩ := ih (f.keep s i)
    obtain ⟨u,v⟩ := f.zero_off s i k f.proper
    rw [f.final_step s] at a
    simp only [gain,u,v,Table.E,Table.diag] at a
    rw [Table.run,a]
    cases h : A.active i k with
    | false => exact ⟨0,by simp⟩
    | true =>
      refine ⟨t+1,?_⟩
      simp only [ite_true,Int.natCast_add,Int.natCast_one,gain]
      ring
theorem sufficient (g : ∀ t : ℕ, 2*cap ≤ 2*x.v A.top +
      2*(t:ℤ)*gain A x k + (t:ℤ)*(t-1)*(A.rate k*x.u k)) : Succeeds A x cap k := by
  right
  intro w _
  have s : Isolated A (A.E k x) k := by
    intro j a b
    have r : A.active k j = false := by
      cases c : A.active k j with
      | false => rfl
      | true => exact (b ((f.above _ c).resolve_left a)).elim
    simp [Table.E,r]
  obtain ⟨t,u⟩ := f.eval s (k::w)
  rw [Table.run,A.T_proj k k (A.later_refl k)] at u
  simp only [gain,Table.E,A.top_active,ite_true,f.self] at u
  have v := g t
  unfold gain at v
  omega
end Tip
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {A : Table.System (m+1)} {D : A.Potential}
variable {x : Vec (Fin (m+1))} {cap : ℤ} {k h : Fin (m+1)}
variable {ks : List (Fin (m+1))}
theorem best_n {n b d : ℕ} (p : 0 < b) (e : n = (d+b-1)/b) (t : ℕ) :
    2*(t:ℤ)*d - (t:ℤ)*(t-1)*b ≤ 2*(n:ℤ)*d - (n:ℤ)*(n-1)*b := by
  have l : d ≤ n*b := by
    have q : d+b-1 < (n+1)*b := by
      rw [e]
      exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul,one_mul] at q
    omega
  have r : n*b ≤ d+b := by
    rw [e]
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  have f : (n:ℤ)*b ≤ (d:ℤ)+b := by exact_mod_cast r
  have g : (d:ℤ) ≤ (n:ℤ)*b := by exact_mod_cast l
  rcases Nat.lt_trichotomy t n with v|v|v
  · have j : ((t:ℤ)+n-1)*b ≤ 2*(d:ℤ) := by
      have u : (t:ℤ)+n-1 ≤ 2*n-2 := by omega
      linarith only [f,mul_le_mul_of_nonneg_right u (Int.natCast_nonneg b)]
    have u : 0 ≤ (n:ℤ)-t := by omega
    linarith only [mul_le_mul_of_nonneg_left j u]
  · rw [v]
  · have j : 2*(d:ℤ) ≤ ((t:ℤ)+n-1)*b := by
      have u : 2*(n:ℤ) ≤ (t:ℤ)+n-1 := by omega
      linarith only [g,mul_le_mul_of_nonneg_right u (Int.natCast_nonneg b)]
    have u : 0 ≤ (t:ℤ)-n := by omega
    linarith only [mul_le_mul_of_nonneg_left j u]
theorem win_vertex {b d c n : ℕ} (g : d = 0 ∨
    0 < b ∧ n*d ≤ c+n*(n-1)/2*b) (e : n = (d+b-1)/b) (t : ℕ) :
    2*(t:ℤ)*d - (t:ℤ)*(t-1)*b ≤ 2*(c:ℤ) := by
  rcases g with r | ⟨p,h⟩
  · rw [r,Nat.cast_zero,mul_zero,zero_sub]
    cases t with
    | zero => simp
    | succ t =>
      have q : 0 ≤ (↑(t+1):ℤ) * (↑(t+1)-1)*b := by
        apply mul_nonneg _ (Int.natCast_nonneg _)
        apply mul_nonneg (Int.natCast_nonneg _) (by omega)
      omega
  refine (best_n p e t).trans ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one] at h
    have f : (n+1)*d*2 ≤ c*2+(n+1)*n*b := by
      refine (Nat.mul_le_mul_right _ h).trans ?_
      rw [Nat.add_mul]
      apply Nat.add_le_add_left
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have r : ((n:ℤ)+1)*d*2 ≤ (c:ℤ)*2+(n+1)*n*b := by exact_mod_cast f
    push_cast
    linarith only [r]
theorem tip_last (t : Tip A k) {u c a b : ℕ} (slack : (c:ℤ) = x.v A.top - cap)
    (low : -(a:ℤ) ≤ gain A x k) (slope : (b:ℤ) = A.rate k*x.u k)
    (f : a = 0 ∨ 0 < b ∧ u*a ≤ c+u*(u-1)/2*b) (e : u = (a+b-1)/b) :
    Succeeds A x cap k := by
  apply t.sufficient
  intro v
  have k := win_vertex f e v
  rw [← slope]
  linarith only [k,slack,mul_le_mul_of_nonneg_left low (Int.natCast_nonneg v)]
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {A : Table.System (m+1)} {D : A.Potential}
variable {a : Matrix m} {k i j : Axis m} {x : Vec (Axis m)} {z : Batch m} {c : ℕ}
structure Matches (D : A.Potential) (z : Batch m) (x : Vec (Axis m)) : Prop where
  count : ∀ i, (z.u i:ℤ) = x.u i
  credit : ∀ i, (z.q i:ℤ) = x.v i + ((lift:ℤ)+D.L i)*x.u i
def qty (A : Table.System (m+1)) (j i : Axis m) : ℤ :=
  if A.up j i then A.e j i else 0
def payment (D : A.Potential) (j i : Axis m) : ℤ :=
  (if j = i then A.rate j else 0) +
  if A.up j i then A.e j i*(A.rate j+D.L i-D.L j) + A.cost j i else 0
structure KernelOK (D : A.Potential) (a : Matrix m) : Prop where
  terminal : A.Terminal
  nd : A.states.Nodup
  total : ∀ i, i ∈ A.states
  qty_ok : ∀ j, j ≠ A.top → ∀ i, ((a j).u i:ℤ) = qty A j i
  pay_ok : ∀ j, j ≠ A.top → ∀ i, ((a j).q i:ℤ) = payment D j i
def charge (A : Table.System (m+1)) (k : Axis m) (x : Vec (Axis m)) (i j : Axis m) : ℤ :=
  if j = i then A.diag k x i else 0
theorem portion_sum {f : Axis m → ℕ} {g : Axis m → ℤ}
    (h : ∀ j, j ≠ A.top → A.active k j = true → (f j:ℤ) = g j)
    (u : ∀ j, A.active k j = false → g j = 0)
    (v : g A.top = 0) : (accum (A.remain k) f:ℤ) = total A.states g := by
  unfold Table.remain Table.used
  induction A.states with
  | nil => rfl
  | cons j l ih =>
    rw [List.filter_cons,total]
    cases t : A.active k j with
    | false =>
      rw [if_neg (by decide),u j t,zero_add]
      exact ih
    | true =>
      rw [if_pos rfl,List.filter_cons]
      by_cases q : j = A.top
      · rw [if_neg (by exact fun b => (bne_iff_ne.mp b) q),q,v,zero_add]
        exact ih
      rw [if_pos (bne_iff_ne.mpr q),accum,Int.natCast_add,h j q t,ih]
namespace Matches
variable (h : Matches D z x)
include h
theorem nonnegative (i) : 0 ≤ x.u i := by rw [← h.count];omega
theorem safe (b : z.u i*lift ≤ z.q i) : D.Safe x i := by
  have v : (z.u i:ℤ)*lift ≤ z.q i := by exact_mod_cast b
  rw [h.count,h.credit] at v
  exact ⟨h.nonnegative i,by linarith only [v]⟩
omit h in
theorem tip (t : A.top = Fin.last m) (q : z.Small) :
    field z.raw = z.u A.top ∧ Bulk.credit z.raw = z.q A.top := by
  have w := q.read A.top
  rw [t] at w ⊢
  simpa only [offset,Fin.val_last,Nat.sub_self,Nat.mul_zero,Nat.shiftRight_zero] using w
theorem budget (t : A.top = Fin.last m) (q : z.Small)
    (g : field z.raw * lift + c ≤ Bulk.credit z.raw) :
    (c:ℤ) ≤ x.v A.top ∧ (↑(Bulk.credit z.raw - (field z.raw * lift+c)):ℤ) = x.v A.top - c := by
  have r : (↑(field z.raw):ℤ)*lift+c ≤ Bulk.credit z.raw := by exact_mod_cast g
  obtain ⟨b,e⟩ := tip t q
  rw [b,e,h.credit,h.count,D.top_zero] at r
  rw [Nat.cast_sub g,Nat.cast_add,Nat.cast_mul,b,e,h.credit,h.count,D.top_zero]
  constructor <;> linarith only [r]
variable (w : KernelOK D a)
include w
theorem u_next (k i : Axis m) :
    ((dot a z (A.remain k)).u i:ℤ) = (A.N k x).u i := by
  apply portion_sum
  · intro j f v
    rw [Int.natCast_mul,h.count,w.qty_ok j f,qty,Table.count,v,Bool.true_and]
    split <;> ring
  · intro j f
    simp [Table.count,f]
  simp [Table.count,w.terminal.last]
theorem q_next (k i : Axis m) :
    ((dot a z (A.remain k)).q i:ℤ) = (A.N k x).v i + ((lift:ℤ)+D.L i)*(A.N k x).u i := by
  have r : total A.states (charge A k x i) = A.diag k x i := by
    rw [single w.nd (w.total i) _ (fun j u => by simp [charge,u])]
    simp [charge]
  change _ = A.diag k x i + total A.states (A.score k x i) +
      ((lift:ℤ)+D.L i)*total A.states (A.count k x i)
  rw [← r,← total_mul,← total_add,← total_add]
  apply portion_sum
  · intro j f v
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,h.count,h.credit,w.qty_ok j f,w.pay_ok j f]
    simp only [charge,qty,payment,Table.count,Table.score,v,Bool.true_and]
    by_cases q : j = i
    · subst j
      simp only [Table.diag,v,ite_true]
      split <;> ring
    simp only [if_neg q]
    split <;> ring
  · intro j f
    by_cases q : j = i
    · subst j
      simp [charge,Table.diag,Table.score,Table.count,f]
    simp [charge,Table.score,Table.count,f,q]
  by_cases q : A.top = i
  · subst i
    simp [charge,Table.diag,Table.score,Table.count,w.terminal.free,w.terminal.last]
  simp [charge,Table.score,Table.count,q,w.terminal.last]
theorem next (k : Axis m) (full : Bool) :
    Matches D (overlaid a z (A.remain k) (A.active k) full)
      (if full then A.T k x else A.N k x) := by
  cases full with
  | false => exact ⟨h.u_next w k,h.q_next w k⟩
  | true =>
    constructor
    · intro i
      simp only [overlaid,ite_true,part,Int.natCast_add,h.u_next w,Table.T,Vec.add,Table.E]
      cases A.active k i <;> simp [h.count,add_comm]
    intro i
    simp only [overlaid,ite_true,part,Int.natCast_add,h.q_next w,Table.T,Vec.add,Table.E]
    cases A.active k i <;> simp [h.credit]
    ring
end Matches
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {A : Table.System (m+1)} {D : A.Potential}
variable {a : Matrix m} {k i j : Axis m} {x : Vec (Axis m)} {z : Batch m} {c : ℕ}
structure Script (p : Program) (D : A.Potential) (a : Matrix m) : Prop where
  top : A.top = Fin.last m
  flat : p.flat = unitLine m
  inc : A.Increasing
  kernel : KernelOK D a
  col : ∀ j, j ≠ A.top → Window p a (A.remain j)
  height : ∀ j, j ≠ A.top → (p.atR j.val).height = offset j
  mask : ∀ j, j ≠ A.top → (p.atR j.val).mask = marker (A.active j)
  above : ∀ j, j ≠ A.top → (p.atR j.val).children = (A.remain j).map Fin.val
  peers : ∀ j, j ≠ A.top → ∀ w ∈ (p.atR j.val).succ,
    ∃ k, k ≠ A.top ∧ j.val < k.val ∧ A.active j k = true ∧ w = marker (A.active k)
  tip : ∀ j, j ≠ A.top → (p.atR j.val).succ = [] → Tip A j
  cost : ∀ j, j ≠ A.top → ((p.atR j.val).pay:ℤ) = payment D j A.top
  rate : ∀ j, j ≠ A.top → ((p.atR j.val).r:ℤ) = A.rate j
  catches : ∀ {y : Vec (Axis m)} {k}, Support A y k → D.Safe y A.top → Catches D y (A.remain k)
def Family (A : Table.System (m+1)) (l : List (Axis m)) : Prop :=
  (∀ k ∈ l, k ≠ A.top) ∧ ∀ j ∈ l, ∀ k, k ≠ A.top → A.active j k = true → k ∈ l
theorem upperFamily (b : A.Increasing) (i : Axis m) : Family A (A.remain i) := by
  simp only [Family,Table.remain,Table.used,List.mem_filter,bne_iff_ne]
  exact ⟨fun _ h => h.2,fun j h k a c => ⟨⟨b.has k,b.mono i j k h.1.2 c⟩,a⟩⟩
theorem bypass_true {d : ℕ} {l : List ℕ} (h : bypass d l = true) :
    ∃ w ∈ l, d &&& w = d := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [bypass,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with q|q
    · exact ⟨a,by simp,q⟩
    obtain ⟨w,u,g⟩ := ih q
    exact ⟨w,by simp [u],g⟩
def Fired (p : Program) (f : Again) (x cap m c : ℕ) (r : Row) : Prop :=
  m &&& r.mask = 0 ∨
  (∃ w ∈ r.succ, (m &&& r.mask) &&& w = (m &&& r.mask)) ∨
  (r.succ = [] ∧ last x c r = true) ∨
  ∃ full t, 0 < f r.children (p.shift x r full) (if full then cap else 0) t
theorem keep_visiting {r : ℕ} {u : ℕ → ℕ} (a : 0 < if r == 0 then 0 else u r) :
    r ≠ 0 ∧ 0 < u r := by
  split at a
  · omega
  next b => exact ⟨mt beq_iff_eq.mpr b,a⟩
theorem seen {f : Again} {x cap d c t : ℕ} {l : List ℕ}
    (b : 0 < p.visit f x cap d c l t) (i : ℕ) (u : i ∈ l) :
    Fired p f x cap d c (p.atR i) := by
  induction l generalizing t with
  | nil => contradiction
  | cons j l ih =>
    rw [Program.visit] at b
    dsimp only at b
    obtain ⟨v,e⟩ := keep_visiting (u:=p.visit f x cap d c l) b
    rcases List.mem_cons.mp u with rfl|a
    · unfold Fired
      split at v
      · next w =>
        rw [Bool.or_eq_true,beq_iff_eq] at w
        exact w.imp_right (fun k => .inl (bypass_true k))
      · split at v
        · next a =>
          split at v
          · next z => exact .inr (.inr (.inl ⟨List.isEmpty_iff.mp a,z⟩))
          contradiction
        · exact .inr (.inr (.inr ⟨p.pick t,t+1,Nat.zero_lt_of_ne_zero v⟩))
    exact ih e a
theorem last_sound (h : Script p D a) (q : Matches D z x) (t : z.Small)
    (u : k ≠ A.top) (emp : (p.atR k.val).succ = [])
    (slack : field z.raw * lift + c ≤ credit z.raw)
    (b : last z.raw (credit z.raw - (field z.raw*lift+c)) (p.atR k.val) = true) :
    Succeeds A x c k := by
  have f := h.tip k u emp
  obtain ⟨l,r⟩ := t.read k
  simp only [last,h.height _ u,l,r,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,
    decide_eq_true_eq] at b
  apply tip_last f (q.budget h.top t slack).2 _ _ b rfl
  · have g := h.cost k u
    simp only [payment,u,ite_false,f.edge,ite_true,f.count,D.top_zero] at g
    apply neg_le.mpr
    have le : ((z.u k * lift:ℕ):ℤ) - (↑(z.q k + (p.atR k.val).pay * z.u k):ℤ) ≤
        (↑(z.u k * lift - (z.q k + (p.atR k.val).pay * z.u k)):ℤ) := by omega
    apply le_trans _ le
    rw [gain,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,q.count,q.credit,g]
    exact le_of_eq (by ring)
  · rw [Nat.cast_mul,q.count,h.rate k u,mul_comm]
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {A : Table.System (m+1)} {D : A.Potential}
variable {a : Matrix m} {k i j : Axis m} {x : Vec (Axis m)} {z : Batch m} {c : ℕ}
def ValidAt (f : Again) (D : A.Potential) := ∀ {s z x c t},
  Family A s → Matches D z x → z.Small → (D.Safe x A.top → Catches D x s) →
  0 < f (s.map Fin.val) z.raw c t → Wins A x c
namespace Script
variable (h : Script p D a)
include h
theorem descent_ok {f : Again} (ih : ValidAt f D)
    (q : Matches D z x) (t : z.Tight) (u : k ≠ A.top)
    {full : Bool} {v : ℕ}
    (b : 0 < f (p.atR k.val).children (p.shift z.raw (p.atR k.val) full)
          (if full then c else 0) v) : Succeeds A x c k := by
  have v0 := h.above k u
  rw [v0,(h.col k u).overlay t h.flat _ v0 (h.mask k u)] at b
  have g := ih (upperFamily h.inc k) (q.next h.kernel k full)
      ((h.col k u).padding t _ full) (h.catches (by
        cases full with
        | true => exact (cold h.inc _ k).2
        | false => exact (cold h.inc _ k).1)) b
  cases full with
  | false => exact .inl g
  | true => exact .inr g
theorem justified {s : List (Axis m)} {f : Again} (ih : ValidAt f D)
    (l : Family A s) (q : Matches D z x) (t : z.Tight) (u : k ∈ s)
    (slack : field z.raw * lift + c ≤ credit z.raw)
    (use : Fired p f z.raw c (p.bad z.raw) (credit z.raw - (field z.raw*lift+c))
              (p.atR k.val)) : Justified D x c s k := by
  have ne := l.1 k u
  rcases use with clear | ⟨w,a0,e⟩ | ⟨emp,g⟩ | ⟨full,a1,b⟩
  · rw [h.mask k ne] at clear
    exact .inl (fun j a => q.safe (clear_mark t h.flat clear j a))
  · obtain ⟨j,f,b,r,rfl⟩ := h.peers k ne w a0
    rw [h.mask k ne] at e
    refine .inr (.inr ⟨j,l.2 k u j f r,b,fun i h' => h.inc.mono _ _ _ r h',?_⟩)
    exact fun i x y => q.safe (clear_diff t h.flat e i x y)
  · exact .inr (.inl (last_sound h q t.small ne emp slack g))
  · exact .inr (.inl (h.descent_ok ih q t ne b))
theorem check (fuel : ℕ) : ValidAt (p.run fuel) D := by
  induction fuel with
  | zero =>
    intro s z x c t _ _ _ _ b
    simp only [Program.run,lt_self_iff_false] at b
  | succ n ih =>
    intro s z x c t family match0 small catches b
    rw [Program.run] at b
    dsimp only at b
    split at b
    · omega
    next test =>
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Bool.not_eq_true,not_lt] at test
      have tight := small.tighten h.flat test.1
      have target := (match0.budget h.top small test.2).1
      have good : D.Safe x A.top := by
        refine ⟨match0.nonnegative _,?_⟩
        rw [D.top_zero,zero_mul,add_zero]
        exact (Int.natCast_nonneg c).trans target
      refine reduce h.inc target ?_ (catches good)
      intro k u
      split at b
      · next a =>
        have clean := clear_bad tight h.flat (beq_iff_eq.mp a)
        exact .inl (fun j _ => match0.safe (clean j))
      · have g := seen b k.val (List.mem_map.mpr ⟨k,u,rfl⟩)
        exact h.justified ih family match0 tight u test.2 g
end Script
open Insert Insert.Census Cover
theorem sound {P : Plan m} {D : P.table.Potential} (pv : P.Valid)
    (h : Script p D a) (n : p.rows.length = m)
    (q : Matches D z P.begin) (u : z.Small)
    {fuel : ℕ} (f : p.valid fuel z.raw = true) : Wins P.table P.begin 1 := by
  let ks := Plan.keys (m:=m)
  have has : ∀ k, k ≠ P.table.top → k ∈ ks := fun j b =>
    List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr b⟩
  have fam : Family P.table ks := ⟨fun _ w => bne_iff_ne.mp (List.mem_filter.mp w).2,
    fun _ _ i b _ => has i b⟩
  have shape : ks.map Fin.val = List.range m := by
    change ((List.finRange (m+1)).filter (· != Fin.last m)).map Fin.val = _
    rw [List.finRange_succ_last]
    simp
    rw [List.filter_eq_self.mpr]
    · apply List.ext_getElem
      · simp
      · intro i h0 h1
        simp
    intro i ui
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ui
    apply bne_iff_ne.mpr
    intro w
    have e := congrArg Fin.val w
    simp at e
    omega
  rw [Program.valid,n,decide_eq_true_eq,← shape] at f
  exact h.check fuel fam q u (catch_all pv has) f
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
def select (d : Word) (p : ℕ) :=
  (List.range d.length).filter (fun i => !p.testBit i && sub (d.getD i 0) p)
def firm {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | k+1 => f (k+1)
theorem firm_eq {α : Type} (f : ℕ → α) (p : ℕ) : firm f p = f p := by cases p <;> rfl
structure MapSet (m : ℕ) where
  d : Word
  ids : Word
  pot : ℕ
namespace MapSet
variable {m : ℕ} (S : MapSet m)
def mask (i : Axis m) : ℕ := S.ids.getD i.val 0
def tag (p : ℕ) := (S.pot >>> (64*(m-S.ids.idxOf p))) % 2^64
def token (p : ℕ) : ℕ :=
  let i := S.ids.idxOf p
  if i ≤ m then 1 <<< (span*(m-i)) else 0
def L (i : Axis m) : ℤ := (S.tag (S.mask i):ℤ) - lift
end MapSet
structure Trace where
  count : ℕ
  value : ℕ
  ok : Bool
def rangeOK (m k x : ℕ) : Bool := x &&& (unitLine m * (2^k-1)) == x
def Trace.trim (m : ℕ) (u v : ℕ) (b : Bool) : Trace :=
  ⟨u,v,b && rangeOK m 20 u && rangeOK m 112 v⟩
structure Scheme (m : ℕ) where
  S : MapSet m
  advance : ℕ
  tip : ℕ → ℕ
  step : ℕ → ℕ → ℤ
namespace Scheme
variable {m : ℕ} (a : Scheme m)
def inc (p i : ℕ) : ℤ := a.step p i + a.advance
def start (p n : ℕ) := a.tip p + n * a.advance
def checks (p : ℕ) (g : ℕ → Trace) (l : Word) : Bool :=
  l.all fun i => (g (put p i)).ok && decide (0 ≤ a.inc p i) && decide (a.inc p i ≤ 2^81)
def join (p n : ℕ) (g : ℕ → Trace) (l : Word) : Trace :=
  let u := a.S.token p
  let v := a.start p n
  let e := fun i => g (put p i)
  Trace.trim m
    (u + accum l (fun i => (e i).count))
    (u*v + accum l (fun i => (e i).value + (e i).count * (a.inc p i).toNat))
    (decide (l.length ≤ 128) && decide (v ≤ 2^112) && a.checks p g l)
def walk : ℕ → ℕ → Trace
  | 0 => firm fun p =>
    let u := a.S.token p
    Trace.trim m u (u*a.start p 0) ((select a.S.d p).isEmpty && decide (a.start p 0 ≤ 2^112))
  | n+1 => firm fun p => a.join p (n+1) (walk n) (select a.S.d p)
end Scheme
def toll : ℕ := 2^80
namespace MapSet
variable {m : ℕ} (S : MapSet m)
def left (p : ℕ) := (List.range S.d.length).countP (fun i => !p.testBit i)
def costs (f : Tariff) : Scheme m :=
  ⟨S,toll,S.tag,fun p i => f.rate p + f.edge p i⟩
def late (c : ℕ) : Scheme m :=
  ⟨S,0,fun _ => 0,fun p i => if i == S.d.length-1 && !sub c p then 1 else 0⟩
def table (f : Tariff) (p : ℕ) := (S.costs f).walk (S.left p) p
def inc (j i : Axis m) : Bool := sub (S.mask j) (S.mask i)
def up (j : Axis m) : List (Axis m) := (Plan.keys (m:=m)).filter (S.inc j)
def covers (j : Axis m) := (S.up j).filter fun i =>
  let bits := S.mask j ^^^ S.mask i
  decide (j.val < i.val) && (bits &&& (bits-1) == 0)
def lhs (f : Tariff) (p : ℕ) : ℕ :=
  (S.table f p).value + (f.rate p).toNat * (S.table f p).count
def rhs (f : Tariff) (p : ℕ) : ℕ :=
  (S.tag p + S.left p * toll) * (S.table f p).count
def pay (f : Tariff) (p : ℕ) := S.lhs f p - S.rhs f p
def row (f : Tariff) (j : Axis m) : Row :=
  let p := S.mask j
  let v := S.pay f p
  { height := offset j
    mat := ((S.table f p).count - S.token p) + scale*v
    mask := marker (S.inc j)
    children := (S.up j).map Fin.val
    succ := (S.covers j).map fun i => marker (S.inc i)
    r := (f.rate p).toNat
    pay := v % radix }
def program (f : Tariff) (hints : ℕ) : Program :=
  ⟨Plan.keys.map (S.row f),unitLine m,hints⟩
def test (f : Tariff) (j : Axis m) : Bool :=
  let p := S.mask j
  let v := S.pay f p
  (S.table f p).ok && decide (0 ≤ f.rate p) && decide (f.rate p ≤ 2^70) &&
    rangeOK m 70 v && (v + S.rhs f p == S.lhs f p) &&
    (! (S.covers j).isEmpty || (S.up j == [j] && (S.table f p).count % radix == 1))
end MapSet
end Bulk
end

section
namespace Bulk
variable {α : Type} {m k x y : ℕ}
theorem parcel [DecidableEq α] {l : List α} (d : l.Nodup) {x b : ℕ} (a : b < radix) :
    ∃ f : α → ℕ, (∀ i, f i ≤ b) ∧
      x &&& pack l (fun _ => b) = pack l f := by
  induction l generalizing x with
  | nil => exact ⟨fun _ => 0, fun _ => Nat.zero_le _,by simp [pack]⟩
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp d
    obtain ⟨g,bg,sg⟩ := ih nd (x:=x/radix)
    let v := x%radix &&& b
    refine ⟨fun j => if j = i then v else g j, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · exact Nat.and_le_right
      exact bg j
    rw [pack,pack,if_pos rfl]
    have cc : pack l (fun j => if j = i then v else g j) = pack l g := by
      exact pack_congr (fun j h => if_neg (fun e : j = i => ne (e ▸ h)))
    rw [cc,← sg]
    have t := pack_bits (x:=x/radix) (y:=pack l (fun _ => b)) (Nat.mod_lt x radix_pos) a
    rw [Nat.mod_add_div] at t
    exact t
theorem extract {f : Axis m → ℕ} (u : ∀ i, f i < radix) (e : x = pack (slots m) f)
    (j : Axis m) : dotAt j x = f j := by rw [e,dotAt,arrived u]
theorem ranged (h : rangeOK m k x = true) (b : 2^k ≤ radix) :
    x = pack (slots m) (fun i => dotAt i x) ∧ ∀ i : Axis m, dotAt i x < 2^k := by
  have sm : 2^k-1 < radix := by have := Nat.two_pow_pos k; omega
  have nd : (slots m).Nodup := (List.nodup_finRange (m+1)).reverse.imp Ne.symm
  obtain ⟨f,w,g⟩ := parcel (x:=x) nd sm
  simp only [rangeOK,beq_iff_eq,unitLine,pack_mul,one_mul] at h
  have a := h.symm.trans g
  have e := extract (fun i => lt_of_le_of_lt (w i) sm) a
  refine ⟨a.trans (pack_congr (fun i _ => (e i).symm)), fun i => ?_⟩
  rw [e]
  have := w i
  have := Nat.two_pow_pos k
  omega
theorem accumPack {l : List α} {x : α → ℕ} {f : α → Axis m → ℕ}
    (b : ∀ i ∈ l, x i = pack (slots m) (f i)) :
    accum l x = pack (slots m) (fun j => accum l (fun i => f i j)) := by
  induction l with
  | nil => exact (pack_zero _).symm
  | cons i l ih =>
    simp only [accum,b i (by simp),ih (fun u h => b u (by simp [h])),pack_add]
theorem accumMax {l : List α} {f : α → ℕ} {a : ℕ}
    (h : ∀ j ∈ l, f j ≤ a) : accum l f ≤ l.length * a := by
  induction l with
  | nil => simp [accum]
  | cons j l ih =>
    rw [accum,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun i h' => h i (by simp [h']))) (h j (by simp))
theorem cnt20 : 2^20 ≤ radix := by decide +kernel
theorem amt70 : 2^70 ≤ radix := by decide +kernel
theorem amt112 : 2^112 ≤ radix := by decide +kernel
structure Good (m : ℕ) (u : Trace) : Prop where
  cnt : u.count = pack (slots m) (fun i => dotAt i u.count)
  val : u.value = pack (slots m) (fun i => dotAt i u.value)
  small : ∀ i : Axis m, dotAt i u.count < 2^20
  fits : ∀ i : Axis m, dotAt i u.value < 2^112
theorem trimmed {g : Trace} (c : rangeOK m 20 g.count = true)
    (v : rangeOK m 112 g.value = true) : Good m g :=
  ⟨(ranged c cnt20).1,(ranged v amt112).1,(ranged c cnt20).2,(ranged v amt112).2⟩
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
variable {α : Type} {m : ℕ}
theorem beacon [DecidableEq α] {l : List α} {i : α} (d : l.Nodup) (h : i ∈ l) :
    pack l (fun j => if j = i then 1 else 0) = radix ^ l.idxOf i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp d
    simp only [pack,idxOf_cons_eq]
    by_cases e : j = i
    · subst j
      have s : pack l (fun j => if j = i then 1 else 0) = 0 := by
        apply Eq.trans _ (pack_zero l)
        exact pack_congr (fun a b => if_neg (fun v : a = i => nm (v ▸ b)))
      simp [s]
    simp only [e,ite_false,zero_add,ih nd ((List.mem_cons.mp h).resolve_left (Ne.symm e)),
      pow_succ,Nat.mul_comm]
theorem slot_index (i : Axis m) : (slots m).idxOf i = m-i.val := by
  have nd : (slots m).Nodup := (List.nodup_finRange (m+1)).reverse.imp Ne.symm
  have a : m-i.val < (slots m).length := by simp [slots]
  have t : (slots m)[m-i.val] = i := by
    apply Fin.ext
    simp only [slots,List.getElem_reverse,List.getElem_finRange, Fin.val_cast,List.length_finRange]
    omega
  have u := nd.idxOf_getElem _ a
  rwa [t] at u
namespace MapSet
variable {S : MapSet m}
structure ListOK (S : MapSet m) : Prop where
  len : S.ids.length = m+1
  nd : S.ids.Nodup
def single (S : MapSet m) (p : ℕ) (j : Axis m) : ℕ := if S.mask j = p then 1 else 0
theorem single_le (S : MapSet m) (p : ℕ) (i : Axis m) : S.single p i ≤ 1 := by
  unfold single;split <;> omega
namespace ListOK
variable (h : S.ListOK)
include h
theorem lt (j : Axis m) : j.val < S.ids.length := by rw [h.len];exact j.isLt
theorem get (j : Axis m) : S.mask j = S.ids[j.val]'(h.lt j) := by
  simp [mask,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (h.lt j)]
theorem pos (j : Axis m) : S.ids.idxOf (S.mask j) = j.val := by
  rw [h.get,h.nd.idxOf_getElem]
theorem uniq {j i : Axis m} (e : S.mask j = S.mask i) : j = i := by
  apply Fin.ext
  rw [← h.pos j,← h.pos i,e]
theorem rep (p : ℕ) : S.token p = pack (slots m) (S.single p) := by
  unfold token
  dsimp only
  split
  next b =>
    let j : Axis m := ⟨S.ids.idxOf p,by omega⟩
    have e : S.mask j = p := by
      rw [h.get j]
      exact List.getElem_idxOf (h.lt j)
    have u : S.single p = fun i => if i = j then 1 else 0 := by
      funext i
      unfold single
      simp only [← e,show (S.mask i = S.mask j) = (i = j) from propext ⟨h.uniq,fun r => congrArg S.mask r⟩]
    have nd : (slots m).Nodup := (List.nodup_finRange (m+1)).reverse.imp Ne.symm
    rw [u,beacon nd (every j),slot_index,Nat.shiftLeft_eq,one_mul,Nat.pow_mul]
    rfl
  next b =>
    symm
    apply Eq.trans _ (pack_zero (slots m))
    apply pack_congr
    intro i _
    unfold single
    apply if_neg
    intro e
    rw [← e,h.pos] at b
    omega
end ListOK
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
namespace Scheme
variable {m n p : ℕ} {a : Scheme m}
theorem halt (ok : (a.walk 0 p).ok = true) : select a.S.d p = [] := by
  simp only [walk,firm_eq,Trace.trim,Bool.and_eq_true] at ok
  exact List.isEmpty_iff.mp ok.1.1.1
theorem expand (ok : (a.walk n p).ok = true) :
    a.walk n p = a.join p n (a.walk (n-1)) (select a.S.d p) := by
  cases n with
  | zero =>
    rw [halt ok,walk,firm_eq,join]
    simp [accum,checks,halt ok]
  | succ n => rw [walk,firm_eq,Nat.add_sub_cancel]
theorem good (ok : (a.walk n p).ok = true) : Good m (a.walk n p) := by
  rw [expand ok] at *
  simp only [join,Trace.trim,Bool.and_eq_true] at ok
  exact trimmed ok.1.2 ok.2
theorem conditions (ok : (a.walk n p).ok = true) :
    (select a.S.d p).length ≤ 128 ∧ a.start p n ≤ 2^112 ∧
    ∀ i ∈ select a.S.d p, (a.walk (n-1) (put p i)).ok = true ∧
      0 ≤ a.inc p i ∧ a.inc p i ≤ 2^81 := by
  rw [expand ok] at ok
  simp only [join,checks,Trace.trim,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,fun i h =>
    let t := ok.1.1.2 i h
    ⟨t.1.1,t.1.2,t.2⟩⟩
def u (a : Scheme m) (n p : ℕ) (j : Axis m) := dotAt j (a.walk n p).count
def v (a : Scheme m) (n p : ℕ) (j : Axis m) := dotAt j (a.walk n p).value
theorem split_u (list : a.S.ListOK) (ok : (a.walk n p).ok = true) (j : Axis m) :
    a.u n p j = a.S.single p j +
      accum (select a.S.d p) (fun i => a.u (n-1) (put p i) j) := by
  obtain ⟨len,_,q⟩ := conditions ok
  have fit (i) (h : i ∈ select a.S.d p) := good (q i h).1
  unfold u
  rw [expand ok]
  apply extract
  · intro l
    have d := accumMax (l:=select a.S.d p) (a:=2^20)
      (f:=fun i => dotAt l (a.walk (n-1) (put p i)).count)
      (fun i h => ((fit i h).small l).le)
    have := a.S.single_le p l
    have := show 1+128*2^20 < radix by decide +kernel
    omega
  · simp only [join,Trace.trim,list.rep]
    rw [accumPack (f:=fun i j => a.u (n-1) (put p i) j)
        (fun i h => (fit i h).cnt),pack_add]
    rfl
theorem split_v (list : a.S.ListOK) (ok : (a.walk n p).ok = true) (j : Axis m) :
    a.v n p j = a.S.single p j * a.start p n +
      accum (select a.S.d p) (fun i =>
        a.v (n-1) (put p i) j + a.u (n-1) (put p i) j * (a.inc p i).toNat) := by
  obtain ⟨len,startOK,q⟩ := conditions ok
  have fit (i) (h : i ∈ select a.S.d p) := good (q i h).1
  let f (i) (k) := a.v (n-1) (put p i) k + a.u (n-1) (put p i) k * (a.inc p i).toNat
  change dotAt j (a.walk n p).value = _
  rw [expand ok]
  apply extract
  · intro l
    have d := accumMax (l:=select a.S.d p) (a:=2^112+2^20*2^81)
      (f:=fun i => f i l) (fun i h => Nat.add_le_add ((fit i h).fits l).le
        (Nat.mul_le_mul ((fit i h).small l).le (by have := (q i h).2.2;omega)))
    have e := Nat.mul_le_mul (a.S.single_le p l) startOK
    have := show 2^112+128*(2^112+2^20*2^81) < radix by decide +kernel
    dsimp only [f] at d
    omega
  · simp only [join,Trace.trim,list.rep,pack_mul]
    rw [accumPack (f:=f) (fun i h => ?_),pack_add]
    rw [(fit i h).val,(fit i h).cnt,pack_mul,pack_add]
    rfl
end Scheme
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
variable {d w : Word} {m n p q i : ℕ}
theorem mem_select : i ∈ select d p ↔
    ∃ h : i < d.length, p.testBit i = false ∧ d[i] &&& p = d[i] := by
  simp only [select,List.mem_filter,List.mem_range,Bool.and_eq_true,Bool.not_eq_true',
    sub,beq_iff_eq]
  constructor
  · rintro ⟨h,u,v⟩
    exact ⟨h,u,by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h] using v⟩
  rintro ⟨h,u,v⟩
  exact ⟨h,u,by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h] using v⟩
def kids (d : Word) (p q i : ℕ) :=
  (blocks d d.length (put p i) q).map (i :: ·)
theorem split_blocks (d : Word) (p q : ℕ) :
    (blocks d d.length p q).Perm
      ((if q = p then [[]] else []) ++ (select d p).flatMap (kids d p q)) := by
  have nodup : ((select d p).flatMap (kids d p q)).Nodup := by
    refine flat_unique (List.nodup_range.filter _) (fun i _ =>
      nodup_map_cons i (nodup_blocks _ _ _ _)) ?_
    intro i _ j _ a h k
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨v,_,e⟩ := List.mem_map.mp k
    exact (List.cons.inj e).1.symm
  have empty : [] ∉ (select d p).flatMap (kids d p q) := by
    simp [List.mem_flatMap,kids]
  apply same (nodup_blocks _ _ _ _) _
  · intro l
    rw [mem_blocks,List.mem_append]
    cases l with
    | nil =>
      apply Iff.intro
      · intro t
        left
        simp [show q = p from t.2.2.symm]
      intro t
      have u := t.resolve_right empty
      split at u
      next e => simp [Block,WordOK,Named,carry,e]
      contradiction
    | cons i w =>
      have eq : i::w ∉ (if q = p then ([[]]:List Word) else []) := by split <;> simp
      simp only [eq, false_or,List.mem_flatMap,kids,List.mem_map]
      constructor
      · rintro ⟨h,a,c⟩
        obtain ⟨v,b,t,r⟩ := legal_cons.mp a
        exact ⟨i,mem_select.mpr ⟨v,b,t⟩,w,mem_blocks.mpr ⟨fun j u => h j (by simp [u]),r,c⟩,rfl⟩
      rintro ⟨j,g,w',h,e⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      obtain ⟨u,off,v⟩ := mem_select.mp g
      obtain ⟨b,t,r⟩ := mem_blocks.mp h
      exact ⟨fun k x => (List.mem_cons.mp x).elim (fun z => z.symm ▸ u) (b k),
        legal_cons.mpr ⟨u,off,v,t⟩,r⟩
  · split
    · exact List.nodup_cons.mpr ⟨empty,nodup⟩
    exact nodup
namespace Scheme
variable (a : Scheme m)
def score (p : ℕ) : Word → ℤ
  | [] => 0
  | i::w => a.step p i + score (put p i) w
def invoice (p q : ℕ) := (blocks a.S.d a.S.d.length p q).map (a.score p)
theorem split_scores (p q : ℕ) :
    (a.invoice p q).Perm
      ((if q = p then [0] else []) ++
        (select a.S.d p).flatMap (fun i => Tercio.charge (a.step p i) (a.invoice (put p i) q))) := by
  have h := (split_blocks a.S.d p q).map (a.score p)
  apply h.trans
  apply List.Perm.of_eq
  rw [List.map_append,List.map_flatMap]
  congr 1
  · split <;> rfl
  · apply flat_eq
    intro i _
    simp only [kids,invoice,Tercio.charge,List.map_map,Function.comp_def,score]
    simp [Int.add_comm]
theorem spread (p : ℕ) (j : Axis m) :
    size (a.invoice p (a.S.mask j)) = a.S.single p j +
      total (select a.S.d p) (fun i => size (a.invoice (put p i) (a.S.mask j))) ∧
    mass (a.invoice p (a.S.mask j)) =
      total (select a.S.d p) (fun i => mass (a.invoice (put p i) (a.S.mask j)) +
        a.step p i * size (a.invoice (put p i) (a.S.mask j))) := by
  have h := a.split_scores p (a.S.mask j)
  constructor
  · have eq {xs ys : List ℤ} (e : xs.Perm ys) : size xs = size ys := congrArg Int.ofNat e.length_eq
    rw [eq h,size_append,size_flat]
    simp only [size_charge]
    unfold MapSet.single
    split <;> simp
  · rw [mass_perm h,mass_append,mass_flat]
    simp only [mass_charge]
    split <;> simp
end Scheme
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
theorem to_total {α : Type} {s : List α} {f : α → ℕ} {g : α → ℤ}
    (h : ∀ j ∈ s, (f j:ℤ) = g j) : (accum s f:ℤ) = total s g := by
  induction s with
  | nil => rfl
  | cons j l ih =>
    rw [accum,total,Int.natCast_add,h j (by simp),ih (fun i h' => h i (by simp [h']))]
namespace Scheme
variable {m n p : ℕ} {a : Scheme m}
theorem receipt (list : a.S.ListOK) (ok : (a.walk n p).ok = true) (j : Axis m) :
    (a.u n p j:ℤ) = size (a.invoice p (a.S.mask j)) ∧
    (a.v n p j:ℤ) = mass (a.invoice p (a.S.mask j)) +
      a.start (a.S.mask j) n * size (a.invoice p (a.S.mask j)) := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    let q := a.S.mask j
    have e := (conditions ok).2.2
    have less (i) (h : i ∈ select a.S.d p) : n-1 < n := by
      cases n with
      | zero => rw [halt ok] at h; contradiction
      | succ => omega
    have subcases (i) (h : i ∈ select a.S.d p) :=
      ih (n-1) (less i h) (e i h).1
    obtain ⟨len,price⟩ := a.spread p j
    constructor
    · rw [split_u list ok,Int.natCast_add,len]
      exact congrArg (_+·) (to_total fun i h => (subcases i h).1)
    rw [split_v list ok,Int.natCast_add,Int.natCast_mul,len,price]
    have at0 : (a.S.single p j:ℤ) * a.start p n = a.start q n * (a.S.single p j:ℤ) := by
      unfold MapSet.single
      split
      · next t => simp [q,t]
      simp
    rw [at0,Int.mul_add,← total_mul,← Int.add_assoc,Int.add_comm _ ((a.start q n:ℤ)*_),
      Int.add_assoc,← total_add]
    congr 1
    apply to_total
    intro i hi
    have u := subcases i hi
    have raised : ((a.start q n):ℤ) = a.start q (n-1) + (a.advance:ℤ) := by
      have := less i hi
      have h : n = n-1+1 := by omega
      conv => lhs;rw [h,start,Nat.add_mul,one_mul]
      simp [start,add_assoc]
    rw [Int.natCast_add,Int.natCast_mul,u.2,u.1,Int.toNat_of_nonneg (e i hi).2.1]
    change _ = _ + (a.start q n:ℤ) * _
    rw [raised,inc]
    dsimp only [q]
    ring
end Scheme
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
def fee (s : Scene) (w : Weights) : Tariff :=
  .join (.base (s.discount w) (fun _ => 0)) (.mix s.rateRow w)
def base (s : Scene) : Word :=
  let ids := ideals s.codes
  let allowed := ids.filter fun p => !(s.bans.contains p)
  ids.filter (fun p => !(s.bans.contains p) || allowed.any (fun i => sub i p))
def sheet (s : Scene) (pot : ℕ) : MapSet ((base s).length-1) := ⟨s.codes,base s,pot⟩
namespace MapSet
variable {m : ℕ} (S : MapSet m) (s : Scene)
def plan (w : Weights) : Plan m := ⟨S.d,s.bans,fee s w,S.mask⟩
def lateSum (c : ℕ) : Trace := (S.late c).walk S.d.length 0
def fix (c j : ℕ) (i : Axis m) : ℤ :=
  let p := S.mask i
  let k := s.multiplicity c j
  if k = 0 then 0 else
  if !sub c p then k else
  if !p.testBit (s.codes.length-1) then 0 else
  let g := S.lateSum c
  Scene.ceiling (k*(dotAt i g.value:ℤ)) (dotAt i g.count)
def mark (i : Axis m) : Weights → ℤ
  | [] => 0
  | (n,a)::l =>
    (match a with
    | .late c j => (n:ℤ) * (-S.fix s c j i)
    | _ => 0) + mark i l
def met : Atom → Bool
  | .late c j => s.multiplicity c j == 0 || (S.lateSum c).ok
  | _ => true
def point (w : Weights) (i : Axis m) : ℤ :=
  let f := fee s w
  let t := S.table f 0
  (dotAt i t.value:ℤ) +
    (f.fixed + S.mark s i w - (↑(S.left 0*toll):ℤ)) * (dotAt i t.count:ℤ)
def first (w : Weights) : Batch m :=
  ⟨fun i => dotAt i (S.table (fee s w) 0).count, fun i => (S.point s w i).toNat⟩
def starts (w : Weights) : Bool :=
  (S.table (fee s w) 0).ok && w.all (fun e => S.met s e.2) &&
    (List.finRange (m+1)).all (fun i => decide (0 ≤ S.point s w i) && decide (S.point s w i < scale))
def ready (w : Weights) : Bool :=
  let f := fee s w
  let p := S.mask (Fin.last m)
  decide (m+1 ≤ 128) && (S.ids.length == m+1) && (p == 2^S.d.length-1) && (S.tag p == lift) &&
    (f.rate p == 0) && Plan.keys.all (S.test f)
def check (w : Weights) (hints fuel : ℕ) : Bool :=
  S.ready s w && S.starts s w && (S.program (fee s w) hints).valid fuel (S.first s w).raw
end MapSet
structure Query where
  s : Scene
  w : Weights
  pot : ℕ
  hints : ℕ
  fuel : ℕ
def Query.check (x : Query) : Bool :=
  x.s.valid x.w && (sheet x.s x.pot).check x.s x.w x.hints x.fuel
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
variable {d : Word} {m p k : ℕ}
theorem bit_small (a : p < 2 ^ k) {i : ℕ} (u : p.testBit i = true) : i < k := by
  by_contra e
  have t := a.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt e))
  rw [Nat.testBit_lt_two_pow t] at u
  contradiction
theorem mem_legal (h : p ∈ ideals d) : Legal d p := by
  induction d using rev_ind generalizing p with
  | z =>
    simp [ideals] at h
    subst p
    simp [Legal,PrefixClosed]
  | s d x ih =>
    rw [grow_ideals,List.mem_append] at h
    have len : (d ++ [x]).length = d.length+1 := by simp
    rcases h with old | new
    · obtain ⟨le,t⟩ := ih old
      refine ⟨by rw [len,pow_succ];omega,?_⟩
      intro i _ u j v
      have l := bit_small le u
      rw [List.getElem_append_left l] at v
      exact t i l u j v
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp new
    obtain ⟨a,b⟩ := List.mem_filter.mp hy
    obtain ⟨le,t⟩ := ih a
    have s := included.mp (beq_iff_eq.mp b)
    refine ⟨by rw [len,pow_succ,Nat.or_two_pow_eq_add_of_lt le];omega,?_⟩
    intro i hi u j v
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at u ⊢
    rcases u with f|e
    · have l := bit_small le f
      rw [List.getElem_append_left l] at v
      exact ⟨(t i l f j v).1,.inl (t i l f j v).2⟩
    subst i
    rw [List.getElem_append_right (Nat.le_refl _)] at v
    simp only [Nat.sub_self,List.getElem_cons_zero] at v
    exact ⟨bit_small le (s j v),.inl (s j v)⟩
theorem ordered (d : Word) : (ideals d).Pairwise (· < ·) := by
  induction d using rev_ind with
  | z => simp [ideals]
  | s d x ih =>
    let l := (ideals d).filter fun v => x &&& v == x
    have eq : l.map (fun v => v ||| 2 ^ d.length) = l.map (fun v => v + 2 ^ d.length) :=
      List.map_congr_left fun _ h => Nat.or_two_pow_eq_add_of_lt (mem_legal (List.mem_filter.mp h).1).1
    rw [grow_ideals,eq,List.pairwise_append]
    refine ⟨ih,?_,?_⟩
    · rw [List.pairwise_map]
      exact (ih.filter _).imp (fun h => Nat.add_lt_add_right h _)
    · intro a ha b hb
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact lt_of_lt_of_le (mem_legal ha).1 (Nat.le_add_left _ _)
namespace MapSet
variable {S : MapSet m} {s : Scene} {w : Weights}
structure Layout (S : MapSet m) (s : Scene) : Prop where
  codes : S.d = s.codes
  entries : S.ids = base s
theorem sheet_layout (s : Scene) (pot : ℕ) : (sheet s pot).Layout s := ⟨rfl,rfl⟩
namespace Layout
variable (h : S.Layout s)
include h
theorem sorted : S.ids.Pairwise (· < ·) := by
  rw [h.entries]
  exact (ordered s.codes).filter _
theorem layout (len : S.ids.length = m+1) : S.ListOK :=
  ⟨len,h.sorted.imp (fun a => Nat.ne_of_lt a)⟩
theorem belongs (j : Axis m) (f : S.ListOK) : S.mask j ∈ ideals S.d := by
  have e : S.mask j ∈ S.ids := by rw [f.get j];exact List.getElem_mem _
  rw [h.entries] at e
  rw [h.codes]
  exact (List.mem_filter.mp e).1
theorem valid (w : Weights) (f : S.ListOK) (top : S.mask (Fin.last m) = 2^S.d.length-1) :
    (S.plan s w).Valid := by
  refine ⟨top,?_,?_,?_⟩
  · intro j i b
    change (S.mask j).testBit i = true at b
    change (S.mask (Fin.last m)).testBit i = true
    rw [top,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact bit_small (mem_legal (h.belongs j f)).1 b
  · intro i j subij
    have le : S.mask i ≤ S.mask j := by
      have k : S.mask i &&& S.mask j = S.mask i := included.mpr subij
      exact k ▸ (show S.mask i &&& S.mask j ≤ S.mask j from Nat.and_le_right)
    by_contra z
    have t := List.pairwise_iff_getElem.mp h.sorted _ _ (f.lt j) (f.lt i)
      (Nat.lt_of_not_ge z)
    rw [← f.get,← f.get] at t
    omega
  · intro p a c
    change p ∈ ideals S.d at a
    rw [h.codes] at a
    have z : p ∈ S.ids := by
      rw [h.entries]
      refine List.mem_filter.mpr ⟨a,?_⟩
      rw [Bool.or_eq_true]
      have K {v} (b : v ∉ s.bans) : (!s.bans.contains v) = true := by simp [b]
      rcases c with b|⟨j,g⟩
      · exact .inl (K b)
      have t : S.mask j ∈ S.ids := by rw [f.get j];exact List.getElem_mem _
      rw [h.entries] at t
      obtain ⟨u,b⟩ := List.mem_filter.mp t
      right
      apply List.any_eq_true.mpr
      rw [Bool.or_eq_true] at b
      rcases b with r|r
      · exact ⟨_,List.mem_filter.mpr ⟨u,r⟩,(sub_true _ _).mpr g⟩
      obtain ⟨y,jy,v⟩ := List.any_eq_true.mp r
      exact ⟨y,jy,(sub_true _ _).mpr fun i l => g i ((sub_true _ _).mp v i l)⟩
    have b := List.idxOf_lt_length_iff.mpr z
    let j : Axis m := ⟨S.ids.idxOf p,by rw [← f.len];exact b⟩
    exact ⟨j,(f.get j).trans (List.getElem_idxOf b)⟩
end Layout
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
theorem tally {α : Type} {l : List α} {f : α → ℤ} {b : α → Bool}
    (h : ∀ a ∈ l, f a = if b a then 1 else 0) : mass (l.map f) = (l.countP b:ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,mass_cons,List.countP_cons,h a (by simp),ih (fun u g => h u (by simp [g]))]
    cases b a <;> simp [add_comm]
namespace MapSet
variable {m p c j : ℕ} {S : MapSet m} {s : Scene} {u : Word}
theorem score_zero (c : ℕ) (p : ℕ) (h : S.d.length-1 ∉ u) :
    (S.late c).score p u = 0 := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih =>
    simp only [List.mem_cons,not_or] at h
    obtain ⟨e,g⟩ := h
    rw [Scheme.score,ih _ g]
    simp [late,Ne.symm e]
def wrong (d : Word) (c p : ℕ) (u : Word) : Bool :=
  !sub c (carry p (u.takeWhile (fun i => i != d.length-1)))
theorem score_late (S : MapSet m) (c : ℕ) (p : ℕ)
    (h : S.d.length-1 ∈ u) (nd : u.Nodup) :
    (S.late c).score p u = if wrong S.d c p u then 1 else 0 := by
  induction u generalizing p with
  | nil => contradiction
  | cons i u ih =>
    obtain ⟨nm,d⟩ := List.nodup_cons.mp nd
    rw [Scheme.score]
    by_cases e : i = S.d.length-1
    · subst i
      rw [score_zero _ _ nm]
      simp only [late,wrong,List.takeWhile_cons,beq_self_eq_true,Bool.true_and,
        bne_self_eq_false,Bool.false_eq_true,ite_false,carry,add_zero]
    · have a := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      rw [ih _ a d]
      simp [late,wrong,e,carry]
theorem lateExact (list : S.ListOK) (i : Axis m)
    (last : (S.mask i).testBit (S.d.length-1) = true) (b : (S.lateSum c).ok = true) :
    let l := blocks S.d S.d.length 0 (S.mask i)
    (dotAt i (S.lateSum c).count:ℤ) = l.length ∧
    (dotAt i (S.lateSum c).value:ℤ) = l.countP (wrong S.d c 0) := by
  obtain ⟨q,v⟩ := Scheme.receipt (a:=S.late c) list b i
  constructor
  · rw [Scheme.invoice,size,List.length_map] at q
    exact q
  · apply Eq.trans v
    rw [show (S.late c).start ((S.late c).S.mask i) S.d.length = 0 by simp [late,Scheme.start],
      Nat.cast_zero,zero_mul,add_zero,Scheme.invoice]
    apply tally
    intro w t
    obtain ⟨_,r,h⟩ := mem_blocks.mp t
    apply S.score_late _ _ _ r.1
    have e := (bit_carry 0 w (S.d.length-1)).mp (by rw [h];exact last)
    simpa using e
theorem fixed (lay : S.Layout s) (list : S.ListOK) (i : Axis m)
    (b : S.met s (.late c j) = true) :
    S.fix s c j i = s.correction c j (S.mask i) := by
  simp only [met,Bool.or_eq_true,beq_iff_eq] at b
  simp only [fix,Scene.correction]
  split
  · rfl
  next e =>
    split
    · rfl
    split
    · rfl
    next t =>
      have lt : (S.mask i).testBit (S.d.length-1) = true := by
        rw [lay.codes]
        simpa using t
      obtain ⟨q,v⟩ := lateExact list i lt (b.resolve_left e)
      rw [v,q,lay.codes]
      rfl
theorem marks (lay : S.Layout s) (list : S.ListOK) (i : Axis m)
    {w : Weights} (b : w.all (fun e => S.met s e.2) = true) :
    S.mark s i w = (fee s w).mark (S.mask i) := by
  suffices S.mark s i w = (Tariff.mix s.rateRow w).mark (S.mask i) by
    simpa [fee,Tariff.join,Tariff.base] using this
  induction w with
  | nil => rfl
  | cons term w ih =>
    obtain ⟨n,a⟩ := term
    rw [List.all_cons,Bool.and_eq_true] at b
    simp only [mark,Tariff.mix,Tariff.join,Tariff.mul,ih b.2]
    cases a with
    | late c j =>
      simp only [Scene.rateRow,fixed lay list i (show S.met s (.late c j) = true from b.1)]
    | _ =>
      simp [Scene.rateRow,Tariff.join,Tariff.mul,Scene.voteFee,Tariff.base]
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
namespace MapSet
variable {m p : ℕ} {S : MapSet m} {s : Scene} {f : Tariff} {u : Word} {w : Weights}
def ledger (S : MapSet m) (f : Tariff) (p q : ℕ) :=
  (blocks S.d S.d.length p q).map (f.fees S.d.length p)
theorem scored (f : Tariff) (h : Named S.d.length u) (p : ℕ) :
    (S.costs f).score p u = f.fees S.d.length p u := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih =>
    rw [Scheme.score,Tariff.fees,if_pos (h i (by simp)),ih (fun l g => h l (by simp [g]))]
    rfl
theorem sales (list : S.ListOK) (ok : (S.table f p).ok = true) (i : Axis m) :
    let l := S.ledger f p (S.mask i)
    (dotAt i (S.table f p).count:ℤ) = size l ∧
    (dotAt i (S.table f p).value:ℤ) = mass l + (↑(S.tag (S.mask i)+S.left p*toll):ℤ)*size l := by
  have t := Scheme.receipt (a:=S.costs f) list ok i
  have eq : (S.costs f).invoice p ((S.costs f).S.mask i) = S.ledger f p (S.mask i) := by
    exact List.map_congr_left (fun _ h => scored f (mem_blocks.mp h).1 _)
  rw [eq] at t
  exact t
theorem takeFull {n : ℕ} (a : Named n u) :
    u.takeWhile (fun i => decide (i < n)) = u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.takeWhile_cons,if_pos (decide_eq_true (a i (by simp)))]
    rw [ih (fun j h => a j (by simp [h]))]
theorem billed (S : MapSet m) (f : Tariff) (q : ℕ) :
    (blocks S.d S.d.length 0 q).map (f.bill S.d.length) =
      Tercio.charge (f.fixed + f.mark q) (S.ledger f 0 q) := by
  rw [ledger,Tercio.charge,List.map_map]
  apply List.map_congr_left
  intro u h
  obtain ⟨nm,_,eq⟩ := mem_blocks.mp h
  rw [Tariff.bill,takeFull nm,eq,Function.comp_apply]
  omega
theorem begin_count (S : MapSet m) (s : Scene) (w : Weights) (i : Axis m) :
    (S.plan s w).begin.u i = size (S.ledger (fee s w) 0 (S.mask i)) ∧
    (S.plan s w).begin.v i = mass (S.ledger (fee s w) 0 (S.mask i)) +
      ((fee s w).fixed + (fee s w).mark (S.mask i))*size (S.ledger (fee s w) 0 (S.mask i)) := by
  rw [(S.plan s w).begin_exact (d:=S.d) (n:=S.d.length) (List.take_length) rfl]
  simp only [plan,collect,S.billed,size_charge,mass_charge,true_and]
theorem start_valid (lay : S.Layout s) (list : S.ListOK) (b : S.starts s w = true)
    (D : (S.plan s w).table.Potential) (t : D.L = S.L) :
    Matches D (S.first s w) (S.plan s w).begin ∧ (S.first s w).Small := by
  simp only [starts,Bool.and_eq_true] at b
  have h := b.2
  simp only [List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq,Bool.and_eq_true] at h
  have cnt (i : Axis m) := (sales list b.1.1 i).1
  refine ⟨⟨fun i => (cnt i).trans (S.begin_count s w i).1.symm,?_⟩,?_⟩
  · intro i
    change ((S.point s w i).toNat:ℤ) = _
    rw [Int.toNat_of_nonneg (h i).1,t,(S.begin_count s w i).1,(S.begin_count s w i).2,
         point]
    simp only [marks lay list i b.1.2,cnt i,(sales list b.1.1 i).2,L,Int.natCast_add]
    ring
  · intro i
    have e := (Scheme.good (a:=S.costs (fee s w)) b.1.1).small i
    change dotAt i (S.table (fee s w) 0).count < 2^20 at e
    change dotAt i (S.table (fee s w) 0).count < scale ∧ (S.point s w i).toNat < scale
    have g := h i
    exact ⟨e.trans_le (by decide +kernel),by omega⟩
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
namespace MapSet
variable {m : ℕ} {S : MapSet m} {f : Tariff} {j : Axis m}
def line (S : MapSet m) (f : Tariff) (j : Axis m) : Batch m :=
  ⟨fun i => dotAt i (S.table f (S.mask j)).count - S.single (S.mask j) i,
   fun i => dotAt i (S.pay f (S.mask j))⟩
structure Paid (S : MapSet m) (f : Tariff) (j : Axis m) : Prop where
  ok : (S.table f (S.mask j)).ok = true
  rate : 0 ≤ f.rate (S.mask j)
  upper : f.rate (S.mask j) ≤ 2^70
  range : rangeOK m 70 (S.pay f (S.mask j)) = true
  equation : S.pay f (S.mask j) + S.rhs f (S.mask j) = S.lhs f (S.mask j)
  last : S.covers j = [] → S.up j = [j] ∧ (S.table f (S.mask j)).count % radix = 1
theorem paid (a : S.test f j = true) : S.Paid f j := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,Bool.not_eq_true'] at a
  refine ⟨a.1.1.1.1.1,a.1.1.1.1.2,a.1.1.1.2,a.1.1.2,a.1.2,fun b => ?_⟩
  exact a.2.resolve_left (by simp [b])
namespace Paid
variable (h : S.Paid f j)
include h
theorem fit : Good m (S.table f (S.mask j)) := Scheme.good (a:=S.costs f) h.ok
theorem limits (i : Axis m) : (S.line f j).u i ≤ 2^20 ∧ (S.line f j).q i ≤ 2^70 :=
  ⟨(Nat.sub_le _ _).trans (h.fit.small i).le,((ranged h.range amt70).2 i).le⟩
theorem equationAt (i : Axis m) :
    let p := S.mask j
    let u := dotAt i (S.table f p).count
    dotAt i (S.pay f p) + (S.tag p + S.left p * toll)*u =
      dotAt i (S.table f p).value + (f.rate p).toNat * u := by
  let p := S.mask j
  let a := S.tag p + S.left p * toll
  let b := (f.rate p).toNat
  have t := (Scheme.conditions (a:=S.costs f) h.ok).2.1
  change a ≤ 2^112 at t
  have v : b ≤ 2^70 := by dsimp [b,p];have := h.upper;omega
  obtain ⟨d,r⟩ := ranged h.range amt70
  have lt (i : Axis m) :
      dotAt i (S.pay f p) + a*dotAt i (S.table f p).count < radix := by
    have := Nat.add_le_add (r i).le (Nat.mul_le_mul t (h.fit.small i).le)
    exact lt_of_le_of_lt this (by decide +kernel)
  have st (i : Axis m) :
      dotAt i (S.table f p).value + b*dotAt i (S.table f p).count < radix := by
    have := Nat.add_le_add (h.fit.fits i).le (Nat.mul_le_mul v (h.fit.small i).le)
    exact lt_of_le_of_lt this (by decide +kernel)
  have e := h.equation
  unfold rhs lhs at e
  rw [h.fit.val,h.fit.cnt,d,mul_pack,mul_pack,pack_add,pack_add] at e
  exact (extract lt e.symm i).symm.trans (extract st rfl i)
theorem due (list : S.ListOK) (i : Axis m) :
    let p := S.mask j
    let l := S.ledger f p (S.mask i)
    ((S.line f j).q i:ℤ) = size l * (f.rate p + S.L i - S.L j) + mass l := by
  have e := congrArg Int.ofNat (h.equationAt i)
  obtain ⟨u,v⟩ := sales list h.ok i
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg h.rate,u] at e
  simp only [Int.natCast_add,Int.natCast_mul] at v
  rw [v] at e
  dsimp only [line,L]
  linarith only [e]
end Paid
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
theorem self_ledger {m : ℕ} (S : MapSet m) (f : Tariff) (p : ℕ) :
    S.ledger f p p = [0] := by
  have t : (blocks S.d S.d.length p p).Perm [[]] := by
    refine same (nodup_blocks _ _ _ _) (by simp) ?_
    intro u
    rw [mem_blocks,List.mem_singleton]
    exact ⟨block_same,fun e => by subst u;simp [Block,WordOK,Named,carry]⟩
  have := List.perm_singleton.mp t
  rw [MapSet.ledger,this]
  rfl
theorem empty_ledger {m : ℕ} (S : MapSet m) (f : Tariff) {p q : ℕ} (h : ¬InMask p q) :
    S.ledger f p q = [] := by
  have a : blocks S.d S.d.length p q = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w b
    apply h
    rw [← (mem_blocks.mp b).2.2]
    exact fun i u => (bit_carry p w i).mpr (.inl u)
  rw [MapSet.ledger,a,List.map_nil]
namespace MapSet
variable {m : ℕ} {S : MapSet m} {s : Scene} {w : Weights} {i j : Axis m}
theorem rate_eq (S : MapSet m) (s : Scene) (w : Weights) (j : Axis m) :
    (S.plan s w).table.rate j = (fee s w).rate (S.mask j) := by
  simp only [Plan.table,Plan.assemble,cache_eq,plan]
theorem entry (S : MapSet m) (s : Scene) (w : Weights) (j i : Axis m) :
    let l := S.ledger (fee s w) (S.mask j) (S.mask i)
    (S.plan s w).table.e j i = size l ∧
    (S.plan s w).table.cost j i = mass l := by
  have t := (S.plan s w).edges_exact (d:=S.d) (n:=S.d.length) List.take_length rfl j i
  exact ⟨congrArg Prod.fst t,congrArg Prod.snd t⟩
structure Ready (S : MapSet m) (s : Scene) (w : Weights) : Prop where
  lay : S.Layout s
  list : S.ListOK
  sizeOK : m+1 ≤ 128
  ok : (S.plan s w).Valid
  zero : S.L (Fin.last m) = 0
  stop : (S.plan s w).table.Terminal
  all : ∀ j, j ≠ Fin.last m → S.Paid (fee s w) j
theorem ready_ok (h : S.Layout s) (b : S.ready s w = true) : S.Ready s w := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at b
  have f := h.layout b.1.1.1.1.2
  refine ⟨h,f,b.1.1.1.1.1,h.valid _ f b.1.1.1.2,?_,⟨rfl,?_⟩,?_⟩
  · rw [L,b.1.1.2,sub_self]
  · rw [rate_eq]
    exact b.1.2
  · intro j ne
    exact paid (b.2 j (List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr ne⟩))
namespace Ready
variable (h : S.Ready s w)
include h
theorem e_rate {j : Axis m} (ne : j ≠ Fin.last m) (i : Axis m) :
    ((S.line (fee s w) j).q i:ℤ) =
      (S.plan s w).table.e j i * ((S.plan s w).table.rate j + S.L i - S.L j)
      + (S.plan s w).table.cost j i := by
  obtain ⟨a,b⟩ := S.entry s w j i
  rw [a,b,rate_eq]
  exact (h.all _ ne).due h.list i
def potential (h : S.Ready s w) : (S.plan s w).table.Potential where
  L := S.L
  top_zero := h.zero
  pos_e := fun j i _ => by rw [(S.entry s w j i).1];exact Int.natCast_nonneg _
  pos_rate := fun _ j _ => by
    by_cases u : j = (S.plan s w).table.top
    · rw [u,h.stop.free]
    rw [rate_eq]
    exact (h.all _ u).rate
  local_bound := fun _ j i _ up => by
    have ne : j ≠ (S.plan s w).table.top := by
      intro v
      rw [v,h.stop.last] at up
      contradiction
    rw [← h.e_rate ne i]
    exact Int.natCast_nonneg _
theorem quantity {j : Axis m} (ne : j ≠ Fin.last m) (i : Axis m) :
    ((S.line (fee s w) j).u i:ℤ) = qty (S.plan s w).table j i := by
  have a := (sales h.list (h.all _ ne).ok i).1
  simp only [qty,line,single]
  by_cases e : i = j
  · subst i
    rw [self_ledger] at a
    simp [size] at a
    simp [a,h.ok.strict]
  have z : S.mask i ≠ S.mask j := fun b => e (h.list.uniq b)
  rw [if_neg z,Nat.sub_zero,a]
  by_cases b : InMask (S.mask j) (S.mask i)
  · exact (S.entry s w j i).1.symm.trans (if_pos ((h.ok.strict j i).mpr ⟨Ne.symm e,b⟩)).symm
  rw [empty_ledger _ _ b,if_neg (fun k => b ((h.ok.strict j i).mp k).2)]
  rfl
theorem payment_exact {j : Axis m} (ne : j ≠ Fin.last m) (i : Axis m) :
    ((S.line (fee s w) j).q i:ℤ) = payment h.potential j i := by
  rw [payment,h.e_rate ne i]
  by_cases e : j = i
  · subst i
    obtain ⟨a,b⟩ := S.entry s w j j
    rw [self_ledger] at a b
    simp [h.ok.strict,a,b]
  rw [if_neg e,zero_add]
  split
  · rfl
  next v =>
    have off : ¬InMask (S.mask j) (S.mask i) := fun c =>
      v ((h.ok.strict j i).mpr ⟨e,c⟩)
    obtain ⟨a,b⟩ := S.entry s w j i
    rw [empty_ledger _ _ off] at a b
    simp [a,b]
theorem kernel : KernelOK h.potential (S.line (fee s w)) :=
  ⟨h.stop,List.nodup_finRange _,List.mem_finRange,fun _ e => h.quantity e,fun _ e => h.payment_exact e⟩
end Ready
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
variable {m t : ℕ} {S : MapSet m} {s : Scene} {w : Weights} {i j : Axis m}
theorem initKeys (m : ℕ) :
    Plan.keys (m:=m) = (List.finRange m).map Fin.castSucc := by
  rw [Plan.keys,List.finRange_succ_last]
  simp
namespace MapSet
theorem rowCount (S : MapSet m) (f : Tariff) (t : ℕ) :
    (S.program f t).rows.length = m := by simp [program,initKeys]
theorem getRow (S : MapSet m) (f : Tariff) (t : ℕ) (u : j ≠ Fin.last m) :
    (S.program f t).atR j.val = S.row f j := by
  have b : j.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun e => u (Fin.ext e))
  have v : j.val < (S.program f t).rows.length := by rw [rowCount];exact b
  rw [Program.atR,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem v,Option.getD_some]
  simp [program,initKeys]
namespace Ready
variable (h : S.Ready s w)
include h
theorem active (j : Axis m) : (S.plan s w).table.active j = S.inc j := by
  funext i
  exact Bool.eq_iff_iff.mpr (by rw [h.ok.enabled,inc,sub_true];rfl)
theorem states (j : Axis m) : (S.plan s w).table.remain j = S.up j := by
  rw [Table.remain,Table.used,h.active,up,Plan.keys,List.filter_filter,List.filter_filter]
  change List.filter (fun i => (i != Fin.last m) && S.inc j i) (List.finRange (m+1)) = _
  apply List.filter_congr
  exact fun _ _ => Bool.and_comm _ _
theorem above (a : (S.plan s w).table.active j i = true)
    (b : i ≠ Fin.last m) : i ∈ S.up j := by
  rw [h.active] at a
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr b⟩,a⟩
theorem diagonal (ne : j ≠ Fin.last m) (i : Axis m) :
    S.single (S.mask j) i ≤ dotAt i (S.table (fee s w) (S.mask j)).count := by
  by_cases e : S.mask i = S.mask j
  · have u := (sales h.list (h.all _ ne).ok i).1
    rw [e,self_ledger] at u
    simp [size] at u
    exact u.symm ▸ S.single_le _ _
  exact (show S.single (S.mask j) i = 0 by simp [single,e]).symm ▸ Nat.zero_le _
theorem mat (ne : j ≠ Fin.last m) :
    (S.row (fee s w) j).mat = (S.line (fee s w) j).raw := by
  let g := h.all j ne
  conv =>
    lhs
    simp only [row]
    rw [g.fit.cnt,h.list.rep,pack_sub (fun i _ => h.diagonal ne i), (ranged g.range amt70).1,
        mul_pack,pack_add]
  rfl
theorem column (t : ℕ) (j : Axis m) :
    Window (S.program (fee s w) t) (S.line (fee s w)) ((S.plan s w).table.remain j) := by
  rw [h.states]
  have ne (i) (b : i ∈ S.up j) : i ≠ Fin.last m :=
    bne_iff_ne.mp (List.mem_filter.mp (List.mem_filter.mp b).1).2
  refine ⟨fun i b => ?_,fun i b => ?_,?_,
    fun i b k => ((h.all _ (ne i b)).limits k).1,fun i b k => ((h.all _ (ne i b)).limits k).2⟩
  · rw [S.getRow _ _ (ne i b)]
    rfl
  · rw [S.getRow _ _ (ne i b),h.mat (ne i b)]
  · apply (List.length_filter_le _ _).trans
    rw [initKeys,List.length_map,List.length_finRange]
    have := h.sizeOK
    omega
theorem tip (ne : j ≠ Fin.last m) (d : S.covers j = []) :
    Tip (S.plan s w).table j := by
  obtain ⟨c,b⟩ := (h.all _ ne).last d
  refine ⟨h.ok.increasing,h.stop,h.kernel.nd,ne,(h.ok.enabled _ _).mpr (InMask.refl _),?_,
    (h.ok.strict j _).mpr ⟨ne,h.ok.bounded j⟩,?_⟩
  · intro i a
    by_cases v : i = Fin.last m
    · exact .inr v
    exact .inl (List.mem_singleton.mp (c ▸ h.above a v : i ∈ [j]))
  · rw [(S.entry s w j _).1,← (sales h.list (h.all _ ne).ok _).1]
    change (dotAt (Fin.last m) (S.table (fee s w) (S.mask j)).count:ℤ) = 1
    simp [dotAt,offset,b]
end Ready
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
namespace MapSet
variable {m t : ℕ} {S : MapSet m} {s : Scene} {w : Weights}
theorem Ready.script (h : S.Ready s w) (t : ℕ) :
    Script (S.program (fee s w) t) h.potential (S.line (fee s w)) := by
  refine ⟨rfl,rfl,h.ok.increasing,h.kernel,fun j _ => h.column _ j,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j ne
    rw [getRow _ _ _ ne]
    rfl
  · intro j ne
    rw [S.getRow _ _ ne,h.active]
    rfl
  · intro j ne
    rw [S.getRow _ _ ne,h.states]
    rfl
  · intro j ne
    rw [S.getRow _ _ ne]
    intro b c
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp c
    obtain ⟨v,u⟩ := List.mem_filter.mp u
    obtain ⟨a,g⟩ := List.mem_filter.mp v
    rw [Bool.and_eq_true,decide_eq_true_eq] at u
    refine ⟨i,bne_iff_ne.mp (List.mem_filter.mp a).2,u.1,?_,?_⟩
    · rw [h.active];exact g
    rw [h.active]
  · intro j ne
    rw [S.getRow _ _ ne]
    intro b
    exact h.tip ne (List.map_eq_nil_iff.mp b)
  · intro j ne
    rw [S.getRow _ _ ne,← h.payment_exact ne]
    change ((S.pay (fee s w) (S.mask j) % radix):ℤ) =
      (dotAt (Fin.last m) (S.pay (fee s w) (S.mask j)):ℤ)
    rw [dotAt,offset,Fin.val_last,Nat.sub_self,mul_zero,Nat.shiftRight_zero]
    norm_cast
  · intro j ne
    rw [S.getRow _ _ ne,rate_eq]
    exact Int.toNat_of_nonneg (h.all _ ne).rate
  · intro y k u v
    refine catch_above h.ok (fun j => mem_legal (h.lay.belongs j h.list)) ?_ u v
    intro i a g
    rw [h.states]
    exact h.above a g
theorem winning {fuel : ℕ} (h : S.Layout s) (b : S.check s w t fuel = true) :
    (S.plan s w).Valid ∧ (S.plan s w).table.Terminal ∧
      Wins (S.plan s w).table (S.plan s w).begin 1 := by
  simp only [check,Bool.and_eq_true] at b
  have a := ready_ok h b.1.1
  obtain ⟨f,g⟩ := start_valid h a.list b.1.2 a.potential rfl
  exact ⟨a.ok,a.stop,Bulk.sound a.ok (a.script t) (S.rowCount _ t) f g b.2⟩
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
variable {m : ℕ} (P : Plan m) (a : P.Valid) (e : P.table.Terminal) (good : Wins P.table P.begin 1)
include a e good
theorem margin {d : Word}
    (t : Topological d) (h : d.take P.codes.length = P.codes)
    (v : Absent P.ban (d.drop P.codes.length)) :
    ((outers d P.codes.length).length : Int) ≤
      total (orders d) (P.fee.bill P.codes.length) := by
  have r : P.codes.length ≤ d.length := by
    have := congrArg List.length h
    rw [List.length_take] at this
    omega
  let B := a.model t r h
  apply B.one_each P.fee (a.agrees t r h)
  intro o exterior
  obtain ⟨ps,tail,encoded,ss,last⟩ := B.tracked (a.stocks t r h) v exterior.has
  have asc : ps.Pairwise (fun i j => InMask (P.mask i) (P.mask j)) :=
    (List.pairwise_append.mp (B.growing encoded)).1
  have sorted : ps.Pairwise P.table.increasing := by
    suffices core : ∀ l : List (State m), l ⊆ Plan.keys →
        l.Pairwise (fun i j => InMask (P.mask i) (P.mask j)) →
        l.Pairwise P.table.increasing from core _ ss asc
    intro l
    induction l with
    | nil => intros;exact .nil
    | cons k ks ih =>
      intro p b
      obtain ⟨rel,dn⟩ := List.pairwise_cons.mp b
      refine List.pairwise_cons.mpr ⟨?_,ih (fun {_} g => p (by simp [g])) dn⟩
      intro i mi
      exact ⟨(a.enabled k i).mpr (rel i mi),
        bne_iff_ne.mp (List.mem_filter.mp (p (by simp [mi]))).2⟩
  have done : ∀ k ∈ tail, ∀ j, P.table.active k j = true → j = P.table.top := by
    intro k b j c
    have upper := (a.enabled _ _).mp c
    have eq : P.mask k = P.mask (Fin.last m) := last _ b
    rw [eq] at upper
    exact a.unique j _ (InMask.antisymm (a.bounded j) upper)
  have init : collect (B.beginScores P.fee) = P.begin := (P.begin_exact h rfl).symm
  refine ⟨_,encoded,?_⟩
  rw [e.suffix ps tail done,init]
  exact good ps sorted
theorem positive {d : Word}
    (t : Topological d) (h : d.take P.codes.length = P.codes)
    (v : Absent P.ban (d.drop P.codes.length)) :
    0 < total (orders d) (P.fee.bill P.codes.length) := by
  have val := margin P a e good t h v
  have b := List.length_pos_iff.mpr (outers_nonempty t P.codes.length)
  omega
omit a e good
def Excluded (s : Scene) : Prop := ∀ {d : Word}, Topological d → s.fits d → Estimates d → False
theorem reject (s : Scene) (w : Weights) (pass : s.valid w = true)
    (gain : ∀ {d : Word}, Topological d → s.fits d →
      0 < total (orders (s.ambient d)) ((fee s w).bill s.codes.length)) : Excluded s := by
  intro d t h u
  have above := gain t h
  unfold fee at above
  simp only [Scene.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  let l := orders (s.ambient d)
  have low := s.sum_due w l
    (fun v b => u s pass.1.1 pass.1.2 h v.2 (pass.2 v b))
  have rounded : 10000 * s.discount w ≤ -s.due w := by unfold Scene.discount; omega
  have smaller := Int.mul_le_mul_of_nonneg_right rounded (Int.natCast_nonneg l.length)
  rw [Int.mul_assoc,Int.neg_mul] at smaller
  have split (f g : Tariff) :
      total l ((Tariff.join f g).bill s.codes.length) =
      total l (f.bill s.codes.length) + total l (g.bill s.codes.length) := by
    rw [← total_add]
    exact total_congr _ (Tariff.join_bill f g _)
  rw [split,constant_bill] at above
  omega
theorem Query.proved {q : Query} (h : q.check = true) : Excluded q.s := by
  rw [check,Bool.and_eq_true] at h
  obtain ⟨pv,stop,win⟩ := MapSet.winning (MapSet.sheet_layout q.s q.pot) h.2
  apply reject q.s q.w h.1
  intro d t f
  exact positive _ pv stop win (q.s.order t) (q.s.first f) (q.s.absent f)
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
def Vetted (l : List Scene) : Prop := ∀ s ∈ l, Excluded s
namespace Vetted
variable {l r : List Scene} {s : Scene}
theorem nil : Vetted [] := fun _ h => by contradiction
theorem single (h : Excluded s) : Vetted [s] :=
  fun _ e => (List.mem_singleton.mp e).symm ▸ h
theorem cons (h : Excluded s) (t : Vetted l) : Vetted (s::l) := by
  intro u e
  rcases List.mem_cons.mp e with rfl|e
  · exact h
  exact t _ e
theorem join (a : Vetted l) (b : Vetted r) : Vetted (l ++ r) :=
  by
    intro s u
    rcases List.mem_append.mp u with v|v
    · exact a s v
    exact b s v
theorem sub (from_ count : ℕ) (h : Vetted l) : Vetted ((l.drop from_).take count) :=
  fun s e => h s (List.mem_of_mem_drop (List.mem_of_mem_take e))
theorem all {xs : List Query} (h : xs.all Query.check = true) : Vetted (xs.map Query.s) := by
  intro s e
  obtain ⟨q,b,rfl⟩ := List.mem_map.mp e
  exact Query.proved (List.all_eq_true.mp h q b)
end Vetted
open Cover
abbrev Branch := Cover.Plan
noncomputable def roster : Branch → List Scene :=
  Cover.Plan.rec (motive_1:=fun _ => List Scene) (motive_2:=fun _ => List Scene)
    [] (fun n rs => rs.map (fun r => ⟨n.d,r⟩)) (fun _ x => x) [] (fun _ _ x y => x ++ y)
theorem split_list (cs : List Branch) : roster (.split cs) = cs.flatMap roster := by
  induction cs with
  | nil => rfl
  | cons i l ih =>
    change roster i ++ roster (.split l) = _
    rw [ih,List.flatMap_cons]
theorem listed {n : Node} {r : Request} {p : Branch}
    (b : Found n r p) : (⟨n.d,r⟩:Scene) ∈ roster p := by
  induction b with
  | here m => exact List.mem_map.mpr ⟨r,m,rfl⟩
  | child e _ ih =>
    rw [split_list]
    exact List.mem_flatMap.mpr ⟨_,e,ih⟩
def Routed (h : ℕ) (k : Kind) (n : Node) : Prop :=
  ∃ p : Branch, verify h k n p = true ∧ Vetted (roster p)
def Siblings (h : ℕ) (k : Kind) (ns : List Node) : Prop :=
  ∀ n ∈ ns, Routed h k n
variable {h : ℕ} {k : Kind} {n : Node} {ns : List Node} {p : Branch}
theorem route (v : verify h k n p = true) (b : Vetted (roster p)) : Routed h k n := ⟨p,v,b⟩
theorem siblings_nil : Siblings h k [] := fun _ e => by contradiction
theorem siblings_cons (a : Routed h k n) (b : Siblings h k ns) : Siblings h k (n :: ns) := by
  intro u e
  rcases List.mem_cons.mp e with rfl|e
  · exact a
  exact b u e
theorem merge (a : Siblings h k ns) :
    ∃ cs : List Branch, ns.length = cs.length ∧
      (ns.zip cs).all (fun (v,c) => verify h k v c) = true ∧ Vetted (cs.flatMap roster) := by
  induction ns with
  | nil => exact ⟨[],rfl,rfl,Vetted.nil⟩
  | cons i l ih =>
    obtain ⟨p,t,e⟩ := a i (by simp)
    obtain ⟨cs,len,b,x⟩ := ih (fun n y => a n (by simp [y]))
    refine ⟨p::cs,by simp [len],?_,?_⟩
    · simp [t,b]
    rw [List.flatMap_cons]
    exact e.join x
theorem branch (e : following k n = ns) (a : Siblings h k ns) : Routed (h+1) k n := by
  obtain ⟨cs,r,v,b⟩ := merge a
  exact ⟨.split cs,by rw [verify,e,Bool.and_eq_true];exact ⟨beq_iff_eq.mpr r,v⟩,
    by rw [split_list];exact b⟩
def Exhausted : Prop := ∀ {d : Word}, Topological d → 13 ≤ d.length →
    Crosses d 1 → UniqueChild d → Estimates d → False
theorem all_cases (x : Routed 12 .minima (Cover.root .minima))
    (y : Routed 10 .one (Cover.root .one))
    (z : Routed 10 .many (Cover.root .many)) : Exhausted := by
  obtain ⟨m,tm,a⟩ := x
  obtain ⟨o,to1,b⟩ := y
  obtain ⟨v,tv,c⟩ := z
  intro d t long cr special u
  have elim (k : Kind) (p : Branch) (w : Vetted (roster p)) (q : Applies k p d) : False := by
    obtain ⟨n,r,us,f,eq,nonempty,_,fits⟩ := q
    exact w _ (listed f) t ⟨us,eq,nonempty,fits⟩ u
  rcases combine (root_sound tm) (root_sound to1) (root_sound tv) _ t (after_one t cr)
      long special with h|h|h
  · exact elim _ _ a h
  · exact elim _ _ b h
  · exact elim _ _ c h
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
structure Stop where
  start : ℕ
  finish : ℕ
  ks : List ℕ
  value : ℕ
  cap : ℕ
namespace Stop
def jump (l : List Stop) (ks : List ℕ) (x c t : ℕ) : ℕ :=
  match l with
  | [] => 0
  | a::r =>
    if a.start == t then
      if a.ks == ks && a.value == x && a.cap == c then a.finish else 0
    else jump r ks x c t
def run (p : Program) (l : List Stop) (flags : ℕ) : ℕ → Again
  | 0 => fun _ _ _ _ => 0
  | h+1 => fun ks x cap t =>
    if ((flags >>> t) % 2) == 1 then jump l ks x cap t else
    let goal := field x * lift + cap
    if p.overflow x || decide (credit x < goal) then 0
    else
      let m := p.bad x
      if m == 0 then t
      else p.visit (run p l flags h) x cap m (credit x - goal) ks t
def valid (p : Program) (l : List Stop) (flags fuel : ℕ) (b : Stop) : Bool :=
  0 < run p l flags fuel b.ks b.value b.cap b.start
def Claim (p : Program) (b : Stop) : Prop :=
  ∀ {m : ℕ} {A : Table.System (m+1)} {D : A.Potential} {a : Matrix m},
    Script p D a → ∀ {s z x c},
      Family A s → Matches D z x → z.Small → (D.Safe x A.top → Catches D x s) →
      b.ks = s.map Fin.val → b.value = z.raw → b.cap = c → Wins A x c
def Holds (p : Program) (l : List Stop) : Prop := ∀ b ∈ l, Claim p b
variable {l : List Stop} {p : Program} {flags fuel : ℕ} {b : Stop}
theorem nil (p : Program) : Holds p [] := fun _ h => by contradiction
theorem cons (h : Claim p b) (t : Holds p l) : Holds p (b::l) := by
  intro u e
  rcases List.mem_cons.mp e with rfl|e
  · exact h
  exact t u e
theorem hit {ks : List ℕ} {x c t : ℕ} (a : 0 < jump l ks x c t) :
    ∃ b ∈ l, b.ks = ks ∧ b.value = x ∧ b.cap = c := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [jump] at a
    split at a
    · split at a
      next h =>
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        exact ⟨i,by simp,h.1.1,h.1.2,h.2⟩
      omega
    obtain ⟨v,q,w⟩ := ih a
    exact ⟨v,by simp [q],w⟩
theorem verify {m : ℕ} {A : Table.System (m+1)} {D : A.Potential} {a : Matrix m}
    (h : Script p D a) (g : Holds p l) (fuel : ℕ) : ValidAt (run p l flags fuel) D := by
  induction fuel with
  | zero =>
    intro s z x c t _ _ _ _ b
    simp only [run,lt_self_iff_false] at b
  | succ n ih =>
    intro s z x c t family match0 small catches b
    rw [run] at b
    dsimp only at b
    split at b
    · obtain ⟨v,u,d,e,f⟩ := hit b
      exact g v u h family match0 small catches d e f
    split at b
    · omega
    next test =>
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Bool.not_eq_true,not_lt] at test
      have tight := small.tighten h.flat test.1
      have target := (match0.budget h.top small test.2).1
      have good : D.Safe x A.top := by
        refine ⟨match0.nonnegative _,?_⟩
        rw [D.top_zero,zero_mul,add_zero]
        exact (Int.natCast_nonneg c).trans target
      refine reduce h.inc target ?_ (catches good)
      intro k u
      split at b
      · next a =>
        have clean := clear_bad tight h.flat (beq_iff_eq.mp a)
        exact .inl (fun j _ => match0.safe (clean j))
      · have g := seen b k.val (List.mem_map.mpr ⟨k,u,rfl⟩)
        exact h.justified ih family match0 tight u test.2 g
theorem prove (g : Holds p l) (e : valid p l flags fuel b = true) : Claim p b := by
  intro m A D a h s z x c family match0 small catches ks val cap
  rw [valid,decide_eq_true_eq,ks,val,cap] at e
  exact verify h g fuel family match0 small catches e
theorem main {m : ℕ} {P : Plan m} {D : P.table.Potential} {a : Matrix m} {z : Batch m}
    (pv : P.Valid) (h : Script p D a) (n : p.rows.length = m)
    (q : Matches D z P.begin) (u : z.Small)
    (f : Claim p ⟨1,0,List.range p.rows.length,z.raw,1⟩) : Wins P.table P.begin 1 := by
  let ks := Plan.keys (m:=m)
  have has : ∀ k, k ≠ P.table.top → k ∈ ks := fun j b =>
    List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr b⟩
  have fam : Family P.table ks := ⟨fun _ w => bne_iff_ne.mp (List.mem_filter.mp w).2,
    fun _ _ i b _ => has i b⟩
  have shape : ks.map Fin.val = List.range m := by
    change ((List.finRange (m+1)).filter (· != Fin.last m)).map Fin.val = _
    rw [List.finRange_succ_last]
    simp
    rw [List.filter_eq_self.mpr]
    · apply List.ext_getElem
      · simp
      · intro i h0 h1
        simp
    intro i ui
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ui
    apply bne_iff_ne.mpr
    intro w
    have e := congrArg Fin.val w
    simp at e
    omega
  exact f h fam q u (catch_all pv has) (by simp [n,shape]) rfl rfl
end Stop
namespace Query
variable (q : Query)
def machine : Program := (sheet q.s q.pot).program (fee q.s q.w) q.hints
def root : Stop :=
  ⟨1,0,List.range q.machine.rows.length,((sheet q.s q.pot).first q.s q.w).raw,1⟩
def ready : Bool :=
  let S := sheet q.s q.pot
  q.s.valid q.w && S.ready q.s q.w && S.starts q.s q.w
theorem done {q : Query} (h : q.ready = true) (cert : Stop.Claim q.machine q.root) : Excluded q.s := by
  simp only [ready,Bool.and_eq_true] at h
  have lay := MapSet.sheet_layout q.s q.pot
  have a := MapSet.ready_ok lay h.1.2
  obtain ⟨f,g⟩ := MapSet.start_valid lay a.list h.2 a.potential rfl
  have win := Stop.main a.ok (a.script q.hints) (MapSet.rowCount _ _ _) f g cert
  apply reject q.s q.w h.1.1
  intro d t y
  exact positive _ a.ok a.stop win (q.s.order t) (q.s.first y) (q.s.absent y)
end Query
end Bulk
end
namespace Parts
open Cover Insert Insert.Census Bulk

def earlier : List ℕ → List ℕ → Bool
  | a::u,b::v => if a = b then earlier u v else decide (a < b)
  | _,_ => false

theorem earlier_sound {a b : List ℕ} (e : earlier a b = true) (u v : List ℕ) :
    a ++ u < b ++ v := by
  induction a generalizing b with
  | nil => cases b <;> contradiction
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      rw [List.cons_append,List.cons_append,List.cons_lt_cons_iff]
      by_cases h : x = y
      · exact Or.inr ⟨h,ih (by simpa [earlier,h] using e)⟩
      · exact Or.inl (by simpa [earlier,h] using e)

def Window (l r d : List ℕ) : Prop := (l = [] ∨ l ≤ d) ∧ (r = [] ∨ d < r)

def check (l r : List ℕ) : Nat → Kind → Node → Cover.Plan → Bool
  | 0, _, _, _ => false
  | _+1, t, n, .reserve => earlier n.d l || earlier r n.d ||
      decide (t = .minima ∧ n = ⟨[0,0,1],false⟩)
  | _+1, t, n, .leaf v rs => decide (n = v) && Cover.ready t n rs
  | h+1, t, n, .split cs =>
    let ns := following t n
    (ns.length == cs.length) &&
      (ns.zip cs).all (fun (v,c) => check l r h t v c)

variable {l r : List ℕ} {h : ℕ} {t : Kind} {n : Node} {p : Cover.Plan} {us : List ℕ}

theorem sound (ok : check l r h t n p = true)
    (v : Valid n.d us) (m : Meaning t n us) (len : h ≤ us.length)
    (win : Window l r (n.d ++ us)) : Cover.Hit t p (n.d ++ us) := by
  induction h generalizing n p us with
  | zero => contradiction
  | succ h ih =>
    cases p with
    | reserve =>
      simp only [check,Bool.or_eq_true,decide_eq_true_eq] at ok
      rcases ok with (a|b)|⟨rfl,rfl⟩
      · have z := earlier_sound a us []
        rw [List.append_nil] at z
        rcases win.1 with e|e
        · subst l
          cases n.d <;> simp [earlier] at a
        exact False.elim ((not_lt.mpr e) z)
      · have z := earlier_sound b [] us
        rw [List.append_nil] at z
        rcases win.2 with e|e
        · subst r
          contradiction
        exact False.elim (lt_asymm z e)
      · exact .inl ⟨rfl,us,rfl,by simpa [Meaning] using m⟩
    | leaf a rows =>
      exact verify_sound (h:=h+1) (p:=.leaf a rows) ok v m len
    | split cs =>
      cases us with
      | nil => simp at len
      | cons u us =>
        cases v with
        | cons step rest =>
          obtain ⟨b,hb,mb⟩ := follow m step
          simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
          obtain ⟨c,hc,hpair⟩ := zip_left ok.1 hb
          have vc : check l r h t ⟨n.d ++ [u],b⟩ c = true :=
            List.all_eq_true.mp ok.2 _ hpair
          have res := ih vc rest mb (by simpa using len) (by simpa using win)
          change Cover.Hit t c ((n.d ++ [u]) ++ us) at res
          rw [List.append_assoc,List.singleton_append] at res
          rcases res with a|⟨w,z,ts,hz,e,nz,pz,fz⟩
          · exact .inl a
          · exact .inr ⟨w,z,ts,.child hc hz,e,nz,pz,fz⟩

def Route (l r : List ℕ) (h : ℕ) (t : Kind) :=
  ∃ p, check l r h t (Cover.root t) p = true ∧ Vetted (roster p)

theorem Route.obstruct (a : Route l r h t) (legal : Topological ((Cover.root t).d ++ us))
    (m : Meaning t (Cover.root t) us) (len : h ≤ us.length)
    (win : Window l r ((Cover.root t).d ++ us))
    (u : Insert.Census.Estimates ((Cover.root t).d ++ us)) :
    Reserved t ((Cover.root t).d ++ us) := by
  obtain ⟨p,hp,v⟩ := a
  rcases sound hp legal.valid m len win with yes|⟨n,q,tail,b,e,ne,_,fits⟩
  · exact yes
  exact (v _ (listed b) legal ⟨tail,e,ne,fits⟩ u).elim

theorem clear (x : Route l r 12 .minima) (y : Route l r 10 .one)
    (z : Route l r 10 .many) {d : List ℕ} (s : Topological d)
    (lg : 13 ≤ d.length) (cr : Crosses d 1) (un : UniqueChild d)
    (u : Insert.Census.Estimates d) (win : Window l r d) : False := by
  have : Reserved .minima d := by
    have a := after_one s cr
    cases d with
    | nil => simp at lg
    | cons i us =>
      have b := s.earlier 0 (by simp)
      simp at b
      have : i = 0 := by omega
      subst i
      exact x.obstruct (us:=us) s (by simpa [Meaning,Cover.root] using a)
        (by simpa using lg) win u
  obtain ⟨_,tail,e,h0⟩ := this
  subst d
  have k : 10 ≤ tail.length := by simp at lg; omega
  by_cases b : 1 ∈ tail
  · have q : Meaning .many (Cover.root .many) tail := by simp [Meaning,Cover.root,Many,b,h0]
    have v := (z.obstruct s q k win u).1
    contradiction
  obtain ⟨h2,h3,h5⟩ := un tail rfl h0 b
  have q : Meaning .one (Cover.root .one) tail := by simp [Meaning,Cover.root,b,h0,h2,h3,h5]
  have v := (y.obstruct s q k win u).1
  contradiction
end Parts

open Bulk Cover
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,5,2],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,1,5,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,21],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,5,2,31,35,0,0,0,0,0] [0,0,1,1,5,3,21,87,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,5,2],⟨[],[0]⟩⟩,[(9925,.height 6),(9423,.vote 1 2),(35619,.vote 2 3),(3963,.vote 4 5),(39909,.vote 5 6),(41,.successor 3),(378,.both 4 5),(742,.both 5 6)],0x10000000ac6ad978100000008a0f5a2a1000000080bfc946100000006f0700ca100000006dfce30c100000005d2262b410000000770d73261000000054c35fa61000000053a643fe10000000438584581000000034fca8f81000000023f03a8410000000315be57e10000000210937bc100000000646cc321000000005129f94100000000459ab2410000000022c545010000000017314e010000000017381641000000000000000,0x30170982e1303040040408000,7⟩,
  ⟨⟨[0,0,1,1,5,3,0],⟨[],[0]⟩⟩,[(41004,.height 7),(17285,.vote 5 7),(25,.successor 2),(12066,.gap 4 6),(681,.both 5 6),(9108,.nested 5 7),(19830,.nested 6 7)],0x1000000222b222e810000001cc64dc0010000001e1d2d9b3100000018bb35fd0100000017d6370781000000143e6c59610000001521a5141100000011168b4a3100000011177545e10000000d7fa890d10000000ed53cad510000000c22dc667100000008fd5b404100000006be05f10100000011169519c10000000d7fb0bdc10000000acb1eca51000000081a2158a100000006be0e1e0100000002b26c0c01000000167b504a11000000126f44049100000012df7a47810000000ed6b8af510000000ed8d12f110000000c272835610000000bb227fde100000008ff4726310000000901a70f3100000006c19a72d100000008fd5b404100000006be05f101000000040b9779d100000002b26581a100000008ff50f5c100000006c1a29fc1000000040d10ac5100000002b54940a100000002b26c0c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,3,0],⟨[0],[]⟩⟩,[(15297,.height 6),(14508,.vote 1 2),(22159,.vote 4 5),(22641,.vote 5 6),(618,.both 1 2),(782,.successor 2),(4454,.both 3 4),(9026,.both 4 5),(10515,.nested 5 6)],0x10000000e293869910000000cc65e36210000000b0b3561810000000a27318b310000000915966bd10000000b38d404210000000804061921000000077b358d6100000006699a848100000006c4d6630100000005580939610000000446710da10000000334d631c100000005e0caef5100000004cf2b0e2100000003900251a100000002abfbbb4100000002ac0684310000000111a0d4010000000a2ed853a100000008d114459100000007f70a7c2100000006c4b2118100000005e0ae3b310000000557e385d10000000669804a21000000044653332100000003bd82a7610000000334b80881000000038ff3e70100000002abf72761000000019a5efba100000001119489c1000000038ff4744100000002abf02d71000000019a5fdac100000001118ef50100000001119795c1000000000000000,0xca50800000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,1],⟨[],[0]⟩⟩,[(28623,.height 7),(13309,.vote 5 6),(19742,.vote 6 7),(584,.both 2 3),(584,.successor 3),(8576,.gap 4 6),(8533,.both 5 6),(20047,.nested 6 7)],0x1000000184c7b6dd100000015b9aad011000000163de5675100000013cef616210000001236002cb1000000104b499b31000000104b4422210000000e608d90a10000000d6b2c18710000000b8073af610000000c23fd8e810000000995adf24100000007aaf4a6d100000005c0388ea10000000a8af8009100000008a0445b310000000663be6a4100000004cad1b6a100000004cace800100000001eab900010000000d196a50110000000c241216210000000a8b1c2cb10000000995c21b3100000008a060222100000007ab0610a100000006b5a4987100000005c048af610000000663d28e8100000004cadf724100000002e02626d100000001eac68ea10000000663be6a4100000004cad1b6a100000002e015ac1100000001eabb922100000001eab90001000000000000000,0x10400,4⟩,
  ⟨⟨[0,0,1,1,5,3,2],⟨[],[0]⟩⟩,[(20106,.height 7),(9397,.vote 2 3),(21390,.vote 5 6),(17134,.vote 6 7),(646,.successor 3),(5934,.both 4 5),(11657,.both 5 6),(13736,.nested 6 7)],0x100000012891a22510000001068d349b100000011205c37910000000eb65951410000000b20dd24710000000c1a2d8ab10000000cdadaf2010000000aad9e4b41000000080c627eb1000000088af036a100000007e6037ee1000000071e779bb100000004bc7033510000000445788ea100000007d495aa2100000006683b623100000004bee97741000000038f3b3db1000000038f3f1871000000016c7e8c010000000ab822c19100000009045f2141000000071e72a0b100000005b1e3614100000004457492a1000000038f3b3db1000000016c7b76a100000004beecbd61000000038f3df8210000000222aeb8b1000000016c7da561000000016c80bac1000000000000000,0x461000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,3],⟨[],[0]⟩⟩,[(18383,.height 7),(14831,.vote 2 3),(23694,.vote 5 6),(13857,.vote 6 7),(591,.successor 3),(5425,.both 4 5),(10658,.both 5 6),(12559,.nested 6 7)],0x1000000123da88cd10000001026fed4c10000000ef4fd00410000000d739aadf10000000a2cb20f810000000b10a56c010000000ccab04dd100000009c3689fd1000000075bd228c100000007cf87c8610000000738b060f100000006823fc33100000004548901e100000003e7c327c10000000728deadf100000005db9eb0c10000000456d7fb41000000034123171100000003411c7181000000014d408001000000083e98adf1000000068243ac01000000053506dfd100000003e7c6486100000003411e8331000000014d4227c10000000456d236b100000003411e48a100000001f3e17c71000000014d41f8e1000000014d3ca7a1000000000000000,0x69a4000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,5],⟨[],[0]⟩⟩,[(6999,.height 4),(6999,.height 5),(2311,.height 6),(11046,.height 7),(35063,.vote 2 3),(22247,.vote 5 6),(3758,.vote 6 7),(7208,.both 2 3),(4368,.both 6 7)],0x10000001553d03f01000000129604b0c10000001052d3e1610000000e2ac28de100000011d9b337c10000000cfe6175010000000ea6cdb90100000009dd64ff010000000d223c508100000009152292010000000bd7a6788100000007ab8e910100000007ea6e1801000000048a91b981000000070a2a2e01000000070a30eb0100000003e934750100000003e937ea0100000003e937ea0100000001907d1e010000000bdfae048100000007d294730100000007f0757f4100000004b193f20100000007262f1e8100000003e94a39810000000401354d0100000001908bc40100000003e937090100000001907c6a0100000001907c6a01000000000000000,0x802040000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,5,3,7],⟨[],[0]⟩⟩,[(15950,.height 7),(28817,.vote 2 3),(23480,.vote 5 6),(6747,.vote 6 7),(4571,.both 4 5),(8515,.both 5 6),(11920,.both 6 7)],0x10000000eef9c68710000000d1588a5a10000000c6e1f58910000000ada5f89f10000000916ef9a3100000009525eb6f10000000a5b84b29100000007d0682091000000069d111b310000000694768c8100000006535ded11000000057bc61b7100000003daeb5c71000000034a3d76e100000005fb06f65100000004ef5589f1000000036d5bd81100000002bdce017100000002bde304510000000118bafe01000000057bd03df1000000034a45928100000002bdf2a0710000000118c77ae100000002bddd8ac10000000118b69cc10000000118c76be1000000000000000,0x4280000000,4⟩,
  ⟨⟨[0,0,1,1,5,3,9],⟨[],[0]⟩⟩,[(7685,.height 5),(7685,.height 6),(7685,.height 7),(44712,.vote 2 3),(13286,.vote 3 4),(18948,.vote 5 6)],0x1000000152f735201000000129bd7750100000010083b98010000000d749fbb010000000bbce27d010000000ae103de010000000e2bd93f810000000ae103de01000000097290d5010000000896b23601000000077189620100000005b9cc240100000005b9cc2401000000044b591b0100000007bad3970100000005b9cc240100000005b9cc2401000000044b591b0100000002939bdd0100000001b7bd3e010000000a4e6f740100000006def4f8010000000603165901000000052737ba0100000002939bdd0100000001b7bd3e0100000002939bdd0100000001b7bd3e01000000000000000,0x104000040000,5⟩,
  ⟨⟨[0,0,1,1,5,3,11],⟨[],[0]⟩⟩,[(5807,.height 5),(11018,.height 7),(38842,.vote 2 3),(31466,.vote 5 6),(7257,.vote 6 7),(199,.successor 4),(5410,.both 6 7)],0x10000000ff55873210000000e306f64c10000000c329c7d210000000a625064c1000000098eab3141000000086fe087210000000d49dad76100000009bc1c9d8100000008baf5f38100000007c9af6c4100000005c08c3141000000048b00cbe100000005039d078100000003e4d509c1000000059fdbf1610000000453955b81000000045390e6e1000000033eac021100000001f2688aa1000000014c422141000000053135292100000003e4e90881000000014c50c74100000001f26b3701000000014c477a01000000000000000,0x880009008600000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,13],⟨[],[0]⟩⟩,[(9111,.height 5),(9111,.height 6),(9111,.height 7),(43531,.vote 2 3),(24158,.vote 5 6),(4977,.both 2 3)],0x10000001780024891000000151fcbdb01000000114f1200f10000000ed9ed09c100000010ef9bf2010000000ce5caca01000000127ab285e10000000c34d3b4a10000000e029733710000000a2ead92010000000a5bba6ca100000006c9c90c01000000082e74d391000000051756c90100000007b94056c100000006c9c90c010000000618d1f6a1000000051756c901000000030e00df01000000020955ea01000000092127f101000000061c01be01000000043fb8aea1000000020955ea01000000020955ea01000000000000000,0x44009000,5⟩,
  ⟨⟨[0,0,1,1,5,3,15],⟨[],[0]⟩⟩,[(6170,.height 5),(7773,.height 6),(7031,.height 7),(49950,.vote 2 3),(24800,.vote 5 6),(3475,.vote 6 7),(801,.both 5 6)],0x1000000139594d011000000113f31d9e10000000ee5707c110000000c8f0d85e10000000bc28ec9710000000a36fb5be1000000100df608910000000b5dd1b4910000000ac55ea6510000000905bf8a91000000070f0c0dd100000005801a38a10000000611dbeab10000000482ea158100000006e6046211000000053cf5cb71000000057ca0cab100000003edb64881000000025b79bf010000000192512a0100000004b6df48e100000001924f4fa1000000019240a9a1000000000000000,0x2040480400,5⟩,
  ⟨⟨[0,0,1,1,5,3,21],⟨[],[0]⟩⟩,[(7902,.height 6),(13118,.height 7),(46471,.vote 2 3),(19258,.vote 5 6),(2144,.successor 3),(7361,.both 4 5),(3747,.successor 5)],0x10000001298f1d79100000010804dc1d10000000fb8b293410000000dac2145110000000c49b59a010000000b67a1a0010000000c86fa92d100000008feb950d1000000081cace8a1000000073a98eea10000000a1fee8c810000000870ca5b71000000066145ad0100000004d3761381000000073a833471000000061b29c40100000003b24174d100000002d0350ca100000004d376b081000000021836820100000005e3309471000000046a647f0100000002a63bee0100000001c427f40100000001c42871a1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,5,2,31,35,0,0,0,0,0] [0,0,1,1,5,3,21,87,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,5,2,31,35,0,0,0,0,0] [0,0,1,1,5,3,21,87,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,5,2,31,35,0,0,0,0,0] [0,0,1,1,5,3,21,87,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,5,2,31,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,31,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,2,34],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,2,63],false⟩ [⟨[0,1],[]⟩]],.split [.split [.leaf ⟨[0,0,1,1,5,3,2,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,66],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,99],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,107],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,2,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,3,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,99],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,107],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,3,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,3,5],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,3,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,7,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,3,9],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,3,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,107],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,11,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,3,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,93],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,13,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,3,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,29],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,15,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,3,21,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,85],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,87],false⟩ [⟨[0,1],[]⟩],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.split [.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,5,2,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,2,34],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,2,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,2,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,2,43],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,2,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,2,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,2,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,5,3,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,3,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,21],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,5,2,31,35,0,0,0,0,0] [0,0,1,1,5,3,21,87,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,5,2,31,35],⟨[0,1],[]⟩⟩,[(316,.height 6),(13907,.height 7),(26132,.vote 1 2),(52849,.vote 4 5),(6795,.slope 6 7)],0x100000009b6c5c501000000081fd96801000000081fd968010000000688ed0b010000000a823f9d01000000075466e301000000075466e30100000005bd7a860100000004f200ae01000000035b14510100000004268e2901000000028fa1cc0100000004f1f95b01000000035b0cfe01000000028f9a7901000000028f9a790100000001c427f40100000001c427f40100000000f8b56f0100000002626d88010000000196f3b00100000003f93c9901000000032dca1401000000032dca14010000000262578f010000000262578f010000000196e50a01000000000000000,0x1c0101001030000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,2,31,39],⟨[0,1],[]⟩⟩,[(457,.height 6),(13447,.height 7),(26973,.vote 1 2),(52628,.vote 4 5),(6495,.slope 6 7)],0x1000000099427770100000008065b870100000008065b870100000006788f97010000000a5b0d6f01000000073f758f01000000073f758f0100000005b1a99f0100000004eac3a701000000035cf7b7010000000423ddaf01000000029611bf0100000005b1a99f010000000423ddaf01000000029611bf01000000035cf7b70100000001cf2bc70100000001cf2bc701000000010845cf010000000254b1e801000000018dcbf001000000031b97e0010000000254b1e8010000000254b1e801000000018dcbf001000000000000000,0x1c0002001030000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,2,31,43],⟨[0,1],[]⟩⟩,[(13789,.height 7),(27070,.vote 1 2),(52247,.vote 4 5),(6894,.slope 6 7)],0x10000000a0455ba010000000879d413010000000879d4130100000006ef526c010000000a0455ba0100000006ef526c0100000006ef526c010000000564d0c5010000000564d0c50100000003da4f1e0100000003da4f1e01000000024fcd77010000000564c9720100000003da47cb0100000003150aa101000000024fc62401000000018a88fa01000000024fcd770100000000c54bd001000000024fcd7701000000018a88fa010000000314f4a801000000024fb77e01000000018a7a5401000000000000000,0x1c000c0230000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,2,31,47],⟨[0,1],[]⟩⟩,[(706,.height 6),(12928,.height 7),(31539,.vote 1 2),(48717,.vote 4 5),(6111,.slope 6 7)],0x10000000a4c76150100000008c663af0100000008c663af0100000007405149010000000a4c7615010000000740514901000000074051490100000005ba3ee30100000005ba3ee30100000004342c7d0100000004342c7d0100000002ae1a1701000000067d48160100000004f735b0010000000371234a010000000371234a0100000001eb10e40100000002ae1a1701000000012807b10100000002491b9901000000018612660100000002491b99010000000186126601000000000000000,0x7001100000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,2,31,55],⟨[0,1],[]⟩⟩,[(2242,.height 6),(9640,.height 7),(39045,.vote 1 2),(45375,.vote 4 5),(3699,.slope 6 7)],0x1000000093866b20100000007e474540100000007e4745401000000069081f60100000009e25fe101000000073a7b2501000000073a7b250100000005e688c701000000053c8f980100000003e89d3a010000000492966901000000033ea40b01000000069081f601000000053c8f980100000003e89d3a010000000492966901000000033ea40b010000000294aadc0100000001eab1ad0100000001fdeb8d010000000153f25e0100000001fdeb8d010000000153f25e01000000000000000,0xc0000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,2,31,63],⟨[0,1],[]⟩⟩,[(1939,.height 6),(10188,.height 7),(38039,.vote 1 2),(45710,.vote 4 5),(4124,.slope 6 7)],0x100000009e4a27e010000000889adb1010000000889adb101000000072eb8e40100000009e4a27e01000000072eb8e401000000072eb8e40100000005d3c4170100000005d3c417010000000478cf4a010000000478cf4a01000000031dda7d01000000072eb8e40100000005d3c417010000000478cf4a010000000478cf4a01000000031dda7d01000000031dda7d0100000001c2e5b00100000002087a3001000000015afc2001000000015aed7a01000000000000000,0x30000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,2,31,95],⟨[0,1],[]⟩⟩,[(6390,.height 7),(29712,.vote 1 2),(835,.vote 3 4),(42243,.vote 4 5),(17768,.vote 5 6),(3052,.wait 5 6 5)],0x100000006970cc20100000005d80a3d8100000005b7473381000000051907b901000000069e8258810000000530ded48100000005101bca810000000471dc50010000000401f88481000000035357850100000003a278468100000002f3d74701000000030bb6ef0100000002ac36b1010000000258a84f810000000234d2ba0100000001d5527c0100000001d5527c010000000175d23e0100000002b7d21541000000016da3840100000000bf048d01000000000000000,0x20a98000000000000000000002000000000,6⟩,
  ⟨⟨[0,0,1,1,5,2,31,127],⟨[0,1],[]⟩⟩,[(12143,.height 7),(35017,.vote 1 2),(52840,.vote 4 5)],0x10000000c36b9e5010000000adb4fe8010000000adb4fe801000000097fe5eb010000000c36b9e501000000097fe5eb01000000097fe5eb0100000008247bee0100000008247bee0100000006c911f10100000006c911f101000000056da7f401000000097fe5eb0100000008247bee0100000006c911f10100000006c911f101000000056da7f401000000056da7f40100000004123df70100000004123df70100000002b6d3fa01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,5,2,34],⟨[0,1],[]⟩⟩,[(35206,.height 6),(40330,.vote 4 5),(426,.successor 1),(426,.successor 2),(12019,.gap 3 5),(11593,.both 4 5)],0x100000018e255fff100000014f314eda100000012b5f63811000000115e139d51000000100639b5a10000000eae571ae10000000d567770f10000000bfe9435e10000000d567630510000000bfe92f54100000007f6f06651000000069f0beaa100000018b16533c10000001540fee9d100000013dcf5ecf10000000e95d671510000000d31cd24410000000d31cb938100000007de80e4010000000b8bcd67c100000008f47211c100000006b7567dc1000000040799fb5100000002afbcd2a100000002afbb9201000000000000000,0xa311080000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,2,35],⟨[0,1],[]⟩⟩,[(35101,.height 6),(39296,.vote 4 5),(818,.both 1 2),(818,.successor 2),(12013,.gap 3 5),(11953,.both 4 5)],0x100000018c2b164f100000014edd61bc100000012b0f620f100000011594fc41100000010018e42010000000ea9e7e5210000000d522bdef10000000bfa8269e10000000d5223e1510000000bfa7a6c4100000007f35ab811000000069bab12a10000001ba1737f5100000015380ea4f100000013d2f53b710000000e8eff9a510000000d29e518010000000d29db1b0100000007d87ece0100000008f353b1e100000006b683300100000004071b511100000002af6baba100000002af63ae01000000000000000,0x28c4420000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,2,39],⟨[0,1],[]⟩⟩,[(26827,.height 6),(20470,.vote 4 5),(12938,.both 1 2),(13889,.gap 3 5),(12938,.both 4 5),(12938,.successor 5)],0x1000000147f61f381000000117fdb228100000012a0655791000000111307af710000000ca15780210000000b13f9d8010000000c6aedabe10000000add9003c10000000c6aee81a10000000a591cdaa10000000635770b6100000004a81963410000001164a8ef110000000e6521b3310000000df84d6a6100000007f93f92f100000007c2d553d100000007c2d65f01000000031abc260100000007c2d553d1000000031abb5041000000031abc2601000000000000000,0x14c0000,5⟩,
  ⟨⟨[0,0,1,1,5,2,43],⟨[0,1],[]⟩⟩,[(24617,.height 6),(8130,.vote 3 4),(23941,.vote 4 5),(9704,.both 1 2),(5209,.successor 2),(19408,.both 4 5),(8991,.successor 5)],0x100000015b4a1fd0100000013895bc38100000011f40448810000001034f967010000001176aec1810000000fb7a3e0010000000df88529010000000c39787e0100000008bb5a258100000006fc49e78100000006fc481e01000000053d37e00100000011c21ae1810000000f96d83b010000000c8cfaee010000000ba46b738100000008bb47d601000000053d30ba01000000037e207c01000000053d308d01000000037e18fc01000000000000000,0x2484000,4⟩,
  ⟨⟨[0,0,1,1,5,2,47],⟨[0,1],[]⟩⟩,[(26531,.height 6),(8082,.vote 3 4),(31493,.vote 4 5),(8632,.both 1 2),(17264,.both 4 5),(7998,.successor 5)],0x1000000178baa0d01000000149497e481000000150824820100000012f5f2b18100000012a42f7b810000001091fdab010000001091f06d010000000e7fbb4d010000000a5b3b48810000000848ff89810000000848fc3a010000000636c07b01000000133f8c198100000010488090010000000eb61bde010000000c6d64b8010000000a5b28f9010000000636b33d010000000424777e010000000424761601000000000000000,0x4908000,4⟩,
  ⟨⟨[0,0,1,1,5,2,55],⟨[0,1],[]⟩⟩,[(22369,.height 6),(39348,.vote 4 5),(8260,.both 1 2),(3962,.successor 2),(13773,.gap 3 5),(3691,.both 4 5),(8596,.successor 5)],0x10000001172ffb5310000000f645d81810000000e9f55e5010000000d15552d810000000ac6352ca1000000093c347521000000093c2fbad100000007b22db4a10000000c50446ef10000000a42f19b3100000006281f9c71000000049e1af8e10000000e5f1077b10000000c50690df10000000a4302b2310000000628359571000000049e299ee100000007b23e5301000000031418ee01000000031418ee01000000000000000,0x53000000000,5⟩,
  ⟨⟨[0,0,1,1,5,2,63],⟨[0,1],[]⟩⟩,[(24170,.height 6),(7862,.vote 3 4),(67967,.vote 4 5)],0x1000000167d01f20100000013c97f94010000001439f71501000000118674b70100000012e890920100000010350e340100000010350e34010000000d818bd6010000000d818bd6010000000ace0978010000000ace097801000000081a871a010000001115fd36010000000e627ad8010000000c1f6ffb010000000ace097801000000081a871a01000000081a871a01000000056704bc01000000000000000,0x208000000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,2],⟨[0,1],[]⟩⟩,[(12952,.height 7),(5,.vote 3 4),(18223,.vote 4 5),(24702,.vote 5 6),(16399,.vote 6 7),(373,.successor 2),(3423,.both 3 4),(6724,.both 4 5),(7923,.nested 5 6),(9278,.nested 6 7)],0x10000000e655f21210000000c97ca3ed1000000093acd93110000000aad4d27110000000868539e7100000009dad33271000000074d05c5e1000000083659a5e1000000073c6c631100000006fb0c84b100000005166fcf0100000004ed6c470100000007411590f10000000629004ae10000000533770641000000041b295f51000000041b37c3b10000000276b6670100000008c24a75010000000787467cb10000000628f3b96100000005336e1e41000000041b1ee61100000003b212cd11000000020d913d4100000004844a5b6100000003b2463a6100000002bcc09f41000000020d8e5191000000020d9cb5f100000000d23a5c0100000009e11e2721000000087ca672d100000006fb4689110000000628cc947100000004ed7035e1000000041b4042b10000000276bd3301000000048453832100000003b25136e100000002bccb9bc1000000020d977951000000020da5ddb100000000d241af01000000062ef693a100000005339fb6d1000000041b60a4910000000348e6aff10000000276ab28e1000000020d9c0d3100000000d239d50100000002bcf237d1000000020dd01011000000013b561b7100000000d2377ee100000000d2430261000000000000000,0x180ea763863aa23b53230200000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,3],⟨[0,1],[]⟩⟩,[(10508,.height 7),(1721,.vote 3 4),(19081,.vote 4 5),(27281,.vote 5 6),(24068,.vote 6 7),(221,.successor 2),(2029,.both 3 4),(3987,.both 4 5),(4698,.nested 5 6),(6406,.both 6 7)],0x10000000b910433910000000a55c0431100000008add7ce510000000906fd621100000007e75b5bf1000000084080efb100000006ee73f1f10000000702abd201000000068b519d7100000006031c134100000004fc9ff5f10000000486fc6ea100000005b8860ef1000000055e1b6be1000000043c642a4100000003c5dc1d1100000003c5c8fcf10000000287fe914100000006487ad8b1000000054b8d371100000004be4f5f7100000003e30e1141000000031a95ce6100000002fe6d352100000001e2e58f810000000358ec1f91000000031a99ce91000000023d5fa0c100000001e2f11fb100000001e2ddff910000000105a8f9c10000000539736251000000046d84fe3100000003a7088bd100000002ec07eb01000000026f4ca921000000017601816100000002adb0ac91000000026f5e5b91000000019f9ab5a10000000137b5acb10000000137a28c91000000007cac9dc10000000346c0eb5100000002b928d61100000001f2ac63b100000001760211c100000001379d1ec1000000007ca845e100000001b458e021000000017605452100000000bb07b501000000007cb18601000000007ca23921000000000000000,0x650001d4ec70c3aa043dacc2060040000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,5],⟨[0,1],[]⟩⟩,[(9087,.height 7),(20429,.vote 1 2),(425,.vote 3 4),(23356,.vote 4 5),(18681,.vote 5 6),(9102,.vote 6 7),(2310,.both 3 4),(4304,.both 4 5),(5175,.nested 5 6),(7131,.both 6 7)],0x10000000972f3dba10000000848dea85100000006ead4e1d100000007473c5ca100000007f1153941000000066d4cc341000000056be86641000000058b405de1000000052c0aed9100000004b650739100000003ae513ea100000003538a2fe1000000046caf10b1000000043a90b5310000000326d3ae1100000002c5920bb100000002c58bbf3100000001a9be05a100000005e260165100000004ff3fe3f1000000043abb23110000000360cccbb100000002c5b56741000000027eaab3310000000162dab271000000030e5b5d310000000290d2af9100000001b6e458310000000162c907010000000162c2ba81000000008dea01e1000000042542d87100000004c89f543100000002ed4b5dd1000000035398566100000002ed4653d100000002c59d6d0100000001bd9e381100000001a9cc2a410000000290d2af910000000162c907010000000162c2ba81000000008dea01e100000002d7ec4da100000001a9da50c10000000162d46851000000008df826810000000174ffed61000000008dea03c1000000008de4f9c1000000000000000,0x60768ecd1d5920ea920800000000000000000002000000008000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,7],⟨[0,1],[]⟩⟩,[(7519,.height 7),(25331,.vote 1 2),(794,.vote 3 4),(23173,.vote 4 5),(19258,.vote 5 6),(8269,.vote 6 7),(1912,.both 3 4),(3562,.both 4 5),(4282,.nested 5 6),(5900,.both 6 7)],0x100000007de2d092100000006e7885481000000058e2d47710000000618b0f4f100000006922a9341000000055154c941000000044ab953e100000004964e9a41000000042aa12b0100000003e62dead100000002f2dde6a100000002c0965ec100000003a95aedb10000000392da9c21000000029babb511000000024b2c9231000000024b301ae100000001604db28100000004ecb23af10000000430c042110000000392e1826100000002cb85c551000000024b32521100000002108063a100000001259c01f10000000295bb70b10000000232943ca1000000016b387f9100000001259c97f10000000125a020a10000000075741d81000000040826703100000002c07e2441000000024b17839100000001603a064100000002327e43a100000001258a487100000001258dd1210000000075657781000000026d434df100000001604dbdc1000000012599d8d100000000756f17410000000147ad93d100000000756f8f410000000075726301000000000000000,0x8000000006039cceca3b5991d520200000060000000000000000000e100000000020000698000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,9],⟨[0,1],[]⟩⟩,[(7774,.height 7),(16812,.vote 1 2),(6235,.vote 3 4),(25721,.vote 4 5),(22389,.vote 5 6),(9770,.vote 6 7),(82,.successor 2),(2243,.both 4 5),(3523,.nested 5 6),(5449,.both 6 7)],0x1000000092f70313100000008336d9c110000000775e7bf910000000771b2b241000000087c6e238100000006a3fd4ae100000005bc003951000000058e6b880100000003e1476af1000000036c68cdf100000003e382c5d100000003632ecc8100000003f159c96100000003a49f27a10000000383fb717100000002d2a6237100000001dd2d03f100000001bd0849e1000000052fe3f5110000000476712e4100000003f17c4d51000000036d158e5100000002b5fb99d100000001cac9f3d10000000169489f81000000026226f0c1000000021fbb578100000001dddde03100000001694d336100000000d303c951000000009bf456a10000000522ae471100000003e631c51100000002fe34b381000000031e9a2d8100000001c1ab96a1000000018f51c8a100000001bb9ec931000000014cc34ae100000000851f9ca100000002144320e1000000018f3b57a10000000085128f6100000000c794ba7100000000851638e1000000000000000,0x698000000001107398ecd3a6c6468ecd2492800000080000480000000000000040000000008001800000000000000,8⟩,
  ⟨⟨[0,0,1,1,5,3,2,11],⟨[0,1],[]⟩⟩,[(7283,.height 7),(17796,.vote 1 2),(5741,.vote 3 4),(25907,.vote 4 5),(23151,.vote 5 6),(9769,.vote 6 7),(118,.nested 2 3),(2010,.both 4 5),(3217,.nested 5 6),(5007,.both 6 7)],0x1000000089eb7376100000007b1e11e1100000006ea92e6e100000006fbcb79b100000007f035ca810000000647089381000000054822c2a10000000542284e61000000039e508ba100000003309829b1000000039ef21a61000000033860e1a100000003abe94631000000036b2d15b1000000035381375100000002aeea6fb100000001be17899100000001aa10e72100000004d6bdc1f10000000427a56dd100000003ac2d6ef10000000337e442d1000000028c4b0d2100000001ae3af8e10000000157898c2100000002397e66d100000001fbcb48d100000001c546fd91000000015772a8c100000000c720ab3100000000974aae61000000039e3882d100000002e4fd94e1000000017280d681000000019b9047910000000134afbbc1000000007b7b8a6100000001ee081e8100000001728af5c1000000007b89c1c100000000b92fba21000000007b777241000000000000000,0x6000000b05ce6bb9abb4e60e8c4ed3b320c8440000408000480000000000008006000000000040001810000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,13],⟨[0,1],[]⟩⟩,[(7737,.height 7),(18944,.vote 1 2),(6259,.vote 3 4),(25856,.vote 4 5),(21643,.vote 5 6),(8510,.vote 6 7),(2171,.both 4 5),(3473,.nested 5 6),(5406,.both 6 7)],0x10000000925e900110000000828e8c4e1000000077ce8a9f100000007756491d100000008416493a10000000686ad9da100000005c0c5281100000005907ae1e100000003e4abd231000000036e33664100000003e6305771000000036459b5210000000403ccd26100000003a64f5db10000000361a939b100000002d3aaa22100000001de29d62100000001bd93b841000000054826b871000000048dd26aa100000003f36d24e1000000036aa6b51100000002b71fe6b100000001cba8ae910000000169c9aaa1000000029ac900a10000000220d4711100000001dab61af10000000169d7664100000000d3707961000000009c1deec100000003023e75b100000003200326e100000001c3c793d1000000018fffe8e1000000014d5fcd41000000008557dac1000000018ffb96a1000000008550336100000000855b2fe1000000000000000,0x4800000140e663b34d364a34d24820000008000000000000000000400000000100180000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,2,15],⟨[0,1],[]⟩⟩,[(7270,.height 7),(20245,.vote 1 2),(5951,.vote 3 4),(25281,.vote 4 5),(22084,.vote 5 6),(8785,.vote 6 7),(2040,.both 4 5),(3264,.nested 5 6),(5080,.both 6 7)],0x1000000089a896a0100000007accd420100000006e5ac418100000007051d220100000007c1ce68010000000621d04401000000053d19ba81000000053a78a20100000003a8745f810000000339242e810000000394873381000000032fe5ba0100000003c5b18141000000036ddae881000000032d5a4f8100000002a7ed860100000001c13de88100000001a2a2050100000004f7dd26010000000448c47d8100000003b68207810000000335f60581000000028d41e30100000001aff290810000000153fbe381000000027282fcc100000001ffecd50100000001be086c810000000153fbe38100000000c6a6d5810000000092ad830100000002efc296010000000177dd310100000001393bbe81000000007d46ff010000000177ed9901000000007d4f3301000000007d4f3301000000000000000,0x6000000a03993b34d3309134d20080000040000000000000001000c0000000008003090000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,2,21],⟨[0,1],[]⟩⟩,[(3829,.height 6),(4036,.height 7),(13327,.vote 1 2),(9723,.vote 3 4),(25585,.vote 4 5),(26942,.vote 5 6),(12801,.vote 6 7),(73,.successor 2),(1982,.both 3 4),(1702,.nested 5 6)],0x10000000913885ec1000000082c9892a100000008111736310000000775fdf941000000079a8084e10000000645b26ce100000006428eb4b1000000058f1c8ec100000006824a0d210000000588eb833100000004f6d2cf810000000421fa49010000000310e752d100000002d4033f51000000021d70796100000001e08ec3810000000371ac32710000000247976a0100000004ae81c74100000004046c9821000000038aac9bc100000002973bac61000000021d806b4100000002c7a32ea100000001b8d90e41000000021d7a642100000001e098ae41000000012a06056100000000ed290ac100000001b8dc4bf100000000e6f1180100000002e685ad2100000002609faf3100000001ce86fb81000000016d27010100000001305176710000000079b53a0100000001305a9e310000000079bc8d010000000079bf24c1000000000000000,0xc20080000c91a50002010001804c200001064099184000000000000040000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,23],⟨[0,1],[]⟩⟩,[(2534,.height 6),(4908,.height 7),(13584,.vote 1 2),(9401,.vote 3 4),(25020,.vote 4 5),(27222,.vote 5 6),(12689,.vote 6 7),(70,.successor 2),(1895,.both 3 4),(1627,.nested 5 6),(1050,.both 6 7)],0x100000008ba95746100000007ddcf13b100000007b98a5b61000000072f32cd61000000074db74591000000060c4eff910000000603c588a1000000055dbd3be100000006405fe791000000055a1030d100000004c58bf1410000000400aeb9c100000002f08d545100000002b64e2c110000000207c8ff1100000001cd8f18210000000355ee18210000000236bdd0c1000000047bdb3ec100000003d9479c310000000364de1401000000027c2d04510000000207cdfec100000002aeebba3100000001aaee47f10000000207ca923100000001cd90ab41000000011f0f3cd100000000e4dfd88100000001aaf8080100000000e12c2a410000000245f59cf1000000015d2a3b010000000122ffae810000000074657c410000000122f7e65100000000745f42810000000074670f61000000000000000,0x6012200000c932120004040000600c2000008600c261000000000000001000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,2,29],⟨[0,1],[]⟩⟩,[(4464,.height 6),(2480,.height 7),(26778,.vote 1 2),(4281,.vote 3 4),(28811,.vote 4 5),(23618,.vote 5 6),(7583,.vote 6 7),(1984,.nested 5 6)],0x100000007f638ab0100000007215c7b010000000717a5e8810000000689bdc881000000075f5c100100000005d2055001000000059942100100000004fd2920010000000452df6001000000039a64d001000000040beb5001000000035370c00100000002a20e9801000000025b1a88010000000237a0800100000001f0ac700100000001f0ac700100000001a9b86001000000045bd3db0100000003cdebbb01000000035370c00100000002c588a0010000000237a0800100000001d905c0010000000162c4500100000001a9b860010000000162c45001000000011bd0400100000000d4dc300100000000d4dc3001000000008de82001000000021b3ee00100000001a9b86001000000008de82001000000008de82001000000000000000,0x28006a64d3009d9800008000000000000800e11800000000008000004820440000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,5,3,2,31],⟨[0,1],[]⟩⟩,[(4379,.height 6),(2433,.height 7),(19200,.vote 1 2),(4957,.vote 3 4),(31915,.vote 4 5),(25433,.vote 5 6),(9736,.vote 6 7),(1946,.nested 5 6)],0x100000007e527c581000000071457f6010000000703d23981000000068685cf01000000073b7f278100000005b5b5ff81000000057e09118100000004e4e63001000000043ddbbc810000000388e2640100000003f83fe98100000003434691010000000295485481000000024fac8181000000022cde980100000001e742c50100000001e742c50100000001a1a6f20100000004599c3a8100000003ce683e01000000034334418100000002b8004501000000022ccc488100000001d003d781000000015c01f74100000001a1a6f201000000015c0b1f0100000001166f4c0100000000d0d3790100000000d0d37901000000008b37a60100000001a19f9f01000000008b37a601000000008b305301000000000000000,0x100000019999c3269986989a644484a0000100000000000000000100300000000000040007090000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,35],⟨[0,1],[]⟩⟩,[(5213,.height 6),(10352,.height 7),(16728,.vote 1 2),(39459,.vote 4 5),(9624,.vote 5 6),(529,.successor 2),(4856,.both 3 4),(9540,.both 4 5),(3700,.successor 5)],0x10000000e83e016410000000d5dd28b0100000009efa81c610000000b3af4ce610000000c93b604010000000a10aae0010000000783d962c100000008513acd810000000783d69a4100000007981210c10000000500ccb14100000004d2578d8100000009cdd4054100000008b8211fe100000006cf86544100000005b9d35a4100000005b9cf2d810000000350a6a38100000008b06c9041000000081f842c010000000691cb9661000000056781a801000000043d36bc8100000004193326c100000001e89dca8100000006cf84ca8100000005b9d181c1000000045dd0b4010000000350a894610000000350a519c1000000017ca16801000000066897ea01000000053e4edac100000003e24e0d0100000002e9bbb3e100000002e9b83941000000012a4a4e0100000003e24c348100000002e9ba2a2100000001bf703bc1000000012a4bdb81000000012a491301000000000000000,0xe80000000735dcc9d9348f71acb8cb64d23a44000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,2,39],⟨[0,1],[]⟩⟩,[(5100,.height 6),(9200,.height 7),(20884,.vote 1 2),(34469,.vote 4 5),(12645,.vote 5 6),(4751,.both 3 4),(8851,.both 4 5),(4100,.successor 5)],0x10000000dafbc8f110000000ca883e4b1000000095080b4f10000000ad44343b10000000b999cded1000000097736f0d100000006fedbc8b100000007fab4490100000006fee265d10000000738352d4100000004a3411f71000000048f4582e100000009b1f19f6100000007fac3d251000000067214d78100000005213014e100000005213a009100000002d98f940100000007fc9d671100000007874e40b10000000644f723b100000004e7ead0d100000003fd51ad0100000003ccbc154100000001b5b5eee1000000067219ee31000000052134717100000003c427647100000002d98af21100000002d99336710000000123d30801000000052134717100000002d98af21100000002d99336710000000123d3080100000002d98e94810000000123cf53410000000123d5f061000000000000000,0x40000000191d91b21fcc4688c80000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,2,43],⟨[0,1],[]⟩⟩,[(5668,.height 6),(8201,.height 7),(17944,.vote 1 2),(9639,.vote 3 4),(39311,.vote 4 5),(11037,.vote 5 6),(201,.successor 2),(5467,.both 4 5),(2533,.successor 5)],0x10000000ebc3055f10000000d891c35e10000000bb1f8aec10000000c1173c8810000000de9f8d8a10000000ac4e154a100000008d2d92fd100000008de5cfda100000006d61e83410000000655afd0d100000005adc43df100000005115973e100000008a8383af100000008060821a100000006f7c91af100000005b37330d1000000043915d001000000032ad05c0100000008668f9df100000007d5a529e100000006f7e97b6100000005b393f4a1000000046f3949a10000000288b5c8d100000001e68917e100000005b375c2f1000000051146f2b10000000439141941000000032acd255100000001e67d040100000001445358010000000439141941000000032acd2551000000014453580100000001e67bbaf1000000014450c5e1000000000000000,0x1d980000000034ec9a476aa936a9a469290c00000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,47],⟨[0,1],[]⟩⟩,[(5602,.height 6),(8020,.height 7),(18287,.vote 1 2),(8591,.vote 3 4),(39186,.vote 4 5),(12677,.vote 5 6),(5219,.both 4 5),(2418,.successor 5)],0x10000000e61fcb4710000000d2c69b3e10000000b752336010000000bc557d2c10000000d9a4f86a10000000a8eda82a100000008c3e4ef5100000008c3f20aa100000006c85474410000000642c9a81100000005a27cd47100000005023aece10000000953a1a7d100000007ee3f02a100000007429a425100000005a2859151000000042c7f280100000003215f5e01000000081f3df8710000000789f13de100000006c325a2c1000000058ca852a100000004620620a1000000028124041100000001e0db8ee100000005fb9f44310000000502480831000000044c081da100000003216a4a1100000001e0d2d20100000001408c8c0100000003216a4a1100000001408c8c0100000001409548e1000000000000000,0x5c000000000c9d934474a8692691842260000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,2,55],⟨[0,1],[]⟩⟩,[(4791,.height 6),(9090,.height 7),(17317,.vote 1 2),(55942,.vote 4 5),(8232,.vote 5 6),(164,.successor 2),(4463,.both 3 4)],0x10000000cff3a8a710000000bb28cc9210000000c114eeef10000000a842b73f10000000aa067903100000008effd5231000000092d7d107100000007ddd8e1610000000a7292b921000000088b39de910000000746b2960100000005b98f1b0100000006e7db9521000000065eca24e100000004c391b2310000000435ce7d710000000642a21b9100000003e0d8b38100000007c1b1d96100000006cbb47091000000063b98cbf100000004a76aaa31000000041e588e610000000554cbe091000000030c33720100000004c39224910000000435cf2901000000029f485e31000000021636426100000003e0d942710000000208224c0100000002ad5c37f1000000011224aa010000000112251c61000000000000000,0x180000000000009a46d22240000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,2,63],⟨[0,1],[]⟩⟩,[(5764,.height 6),(5764,.height 7),(17883,.vote 1 2),(7731,.vote 3 4),(47210,.vote 4 5),(15648,.vote 5 6)],0x10000000c758de1010000000b2bbc49010000000b985e58010000000a4e8cc0010000000b985e58010000000904bb28010000000904bb280100000007bae9900100000007bae99001000000067117f801000000067117f8010000000527466001000000061ea392010000000579bac6010000000527466001000000044b655001000000044b65500100000003388bfc0100000005cc2f2c01000000052746600100000004825d940100000003dd74c80100000003388bfc010000000293a3300100000001eeba640100000003dd74c80100000003388bfc010000000293a3300100000001eeba640100000001eeba64010000000149d198010000000149d19801000000000000000,0xc4610c2210300000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,66],⟨[0,1],[]⟩⟩,[(12966,.height 3),(33333,.height 7),(3471,.successor 1),(3624,.gap 3 6),(16590,.gap 4 6),(13272,.nested 5 6),(16743,.successor 6)],0x10000002984247181000000227cdfa6810000001ace228b010000001c806189010000001718d8f701000000182ce1070100000013638f6301000000136cd0c58100000013638f6301000000136cd0c5810000000bf8fc3b010000000b95adde010000001956cc1e01000000146514ae010000001011942c010000000c5c4a98010000000c5c4a9801000000058fee5e01000000249e3695810000001daa4ca00100000019f5030c01000000146514ae0100000010afcb1a0100000010afcb1a01000000094537f201000000146514ae0100000010afcb1a010000000c5c4a9801000000094537f201000000094537f20100000003b549940100000019f5030c01000000146514ae0100000010afcb1a010000000c5c4a9801000000094537f201000000094537f20100000003b54994010000000c5c4a9801000000094537f201000000058fee5e0100000003b549940100000003b5499401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,2,67],⟨[0,1],[]⟩⟩,[(12932,.height 3),(33333,.height 7),(3484,.successor 1),(3651,.gap 3 6),(16583,.gap 4 6),(13266,.nested 5 6),(16750,.successor 6)],0x1000000297dbb35410000002277a65ec10000001acacc0d010000001c7c0497810000001715e903010000001828fbb681000000136105f9010000001369a59d41000000136105f9010000001369a59d410000000bf73fe5010000000b938ea78100000019540f6f010000001462e0b701000000100fd7d6010000000c5af4cc010000000c5af4cc01000000058f548f010000002510cfbe010000001da70d538100000019f22874c10000001462d78f4100000010adf2b08100000010adf2b08100000009442e71410000001462e0b70100000010adfdad010000000c5af4cc010000000944379901000000094437990100000003b4e30a010000001462d78f4100000010adf2b0810000000c5ae9cf8100000009442e714100000009442e714100000003b4dbb7010000000c5af4cc010000000944379901000000058f548f0100000003b4e30a0100000003b4e30a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,2,71],⟨[0,1],[]⟩⟩,[(13270,.height 3),(33333,.height 7),(3357,.successor 1),(3383,.gap 3 6),(16653,.gap 4 6),(13323,.nested 5 6),(16680,.successor 6)],0x100000029bd33aea100000022ab6968610000001aec0e74810000001ca73da7c100000017332a0681000000184f887cc1000000137a3e45810000001388fe3621000000137a3e45810000001388fe36210000000c0866c3810000000ba85987c1000000196f9a370100000014790cfc010000001060ce66010000000c685fdb010000000c685fdb010000000595654b010000002803b315c10000002091e4bb810000001a0e523be100000015de51402100000010c01469c100000010c01469c1000000094e48cea100000015de3e064100000010c003ef010000000d071f8101000000094e3b1301000000094e3b130100000003b8e46e0100000010c01469c1000000094e48cea1000000094e48cea100000003b8ef6a81000000094e3b130100000003b8e46e0100000003b8e46e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,2,75],⟨[0,1],[]⟩⟩,[(4348,.height 4),(40888,.height 7),(92,.successor 1),(18316,.gap 4 6),(18132,.nested 5 6),(18224,.successor 6)],0x10000002cb50ba401000000251e61dd010000001e62769f010000001e5e8edd810000002012c602010000002295f5c5010000001b01edd2010000001bd622c5810000001440c63f01000000143e2bbe0100000010e03d720100000010dda2f101000000195438f001000000144360c00100000015f3a8d00100000010e2d0a0010000000a21b0600100000007994448010000002a3726dc01000000229ddb41010000001bdcb757810000001bdcb7578100000016cbe2d10100000010e2e699010000000caa2ec78100000015f3a8d00100000010e2d0a00100000010e2d0a0010000000caa1c780100000007994448010000000510d8300100000010e2e699010000000caa2ec7810000000510e6d60100000007994448010000000510d83001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,2,79],⟨[0,1],[]⟩⟩,[(4547,.height 4),(40909,.height 7),(18181,.gap 4 6),(18182,.nested 5 6),(18181,.successor 6)],0x10000002cdf8953810000002540d1c8010000001e7aecd4010000001e7ad8afc1000000202c79990100000022b69499810000001b17f7e9010000001bf09b81410000001451e974010000001451de778100000010eef4890100000010eee98c8100000019666027810000001451e5ca81000000165a261e0100000010eef489010000000a28f11081000000079eb3e2010000002a557f6a0100000022b6c08b810000001bf0c020410000001dd86d18c100000016dc3c9b8100000010eefaa3810000000cb33b1041000000165a3aa00100000010ef05a00100000011c7c5e8010000000cb3443801000000079ec28801000000051481b0010000000cb33b104100000005147a5d01000000051481b001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,87],⟨[0,1],[]⟩⟩,[(126,.height 3),(40439,.height 7),(2069,.successor 1),(21191,.gap 3 6),(17054,.nested 5 6),(19122,.successor 6)],0x1000000254ed127c10000001e645f83410000001c5b54ac010000001c0280cdc10000001535a9e58100000014fa746d0100000012d3cb3001000000129895b781000000192e3a600100000019a0a218410000000fa6b0e4010000000f6b7b6b810000001570d0b801000000130ef202810000000be955e2010000000987772c810000000fe1d40d01000000072598770100000023bc5062410000001c96a59bc10000001a34c33cc1000000130f1a4b010000000fe1f0208100000015710053810000000be97502c1000000130f12f8010000000fe1e524010000000987897c010000000725a71d010000000be96bdb0100000004c3c4be010000000be97502c100000004c3cc110100000004c3c4be01000000000000000,0x2000,4⟩,
  ⟨⟨[0,0,1,1,5,3,2,95],⟨[0,1],[]⟩⟩,[(18504,.height 7),(22995,.vote 4 5),(4952,.gap 3 6),(13191,.both 4 5),(26775,.nested 5 6),(13584,.successor 6)],0x1000000196aa888f10000001530d7a061000000089650522100000010db499b2100000007c735b5a1000000113c70d261000000065f3902510000000d7490552100000004504e4ef100000007c1391de100000003204b28f10000000575dae7e100000008008aa5410000000617706731000000054855cab100000003e059176100000001d16e640100000000a16b3e010000001d69795af100000018ad39556100000013d05de2910000001412a373a10000000f670212c100000009b64d7be100000006f2d433e100000009f59f0341000000078a15a83100000006bafb0bb100000004d08f3b6100000002c1a48801000000011986500100000004bfc793e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,2,99],⟨[0,1],[]⟩⟩,[(8683,.height 3),(35266,.height 7),(8305,.successor 1),(8735,.gap 3 6),(17418,.gap 4 6),(6644,.nested 5 6),(14949,.successor 6)],0x100000023571921010000001d801967010000001a418b5501000000184f361701000000165ce0d901000000146a8b9b010000001278365d010000001085e11f010000001278365d010000001085e11f010000000aaee1650100000008bc8c27010000001aed7de30100000015bc9a930100000011691ef3010000000d68ced4010000000d68ced4010000000629f0a301000000250ca268010000001df516220100000019f0ce63010000001459092f010000001054c170010000001054c1700100000008ab09bb01000000163903f081000000127dd1e9010000000df30b03010000000a8b047c810000000a8b047c81000000048a8c4e010000000cfa38480100000009bbaa360100000005d6ffba0100000003e4aa7c0100000003e4aa7c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,2,103],⟨[0,1],[]⟩⟩,[(21116,.height 7),(14721,.vote 4 5),(4789,.gap 3 6),(15953,.both 4 5),(29687,.nested 5 6),(13734,.successor 6)],0x10000001a73cea76100000015dbf316f100000009aa4f3db10000001148e3bf3100000009226c87e100000012907678f10000000770d9fdb10000000e866ad03100000004aef2e0110000000835184e21000000038784fe1100000005fba30e210000000945fa5ed1000000070b6425a10000000683816fd100000004d1eee5a1000000021007c80100000000e899e6010000001f93d392e10000001a3377e27100000014f8e601b1000000167043d6f1000000119db80e310000000a244f352100000007773cca210000000c891353b10000000985fcfa810000000952fd39b100000006d8ea8f81000000036689aa8100000001a666c40100000005f7fd37a100000003d3ee7ba10000000112075e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,2,107],⟨[0,1],[]⟩⟩,[(1233,.height 4),(40665,.height 7),(3241,.vote 4 6),(8572,.successor 1),(24002,.gap 4 6),(6858,.nested 5 6),(15430,.successor 6)],0x1000000254d53af810000001fa95ab4010000001ccd18f8510000001a0561b8810000001f806a5b410000001cae7e584100000019dc750941000000170a855cc100000011852e54510000000ebd6fc1810000000e948a65410000000bc29365c10000001c33ca9a01000000168fd548010000001958f789810000001386a552010000000b47eaa4010000000875effb010000002753196de100000020b9e13e610000001a05742f110000001aff2eb2010000001509786b810000000dad11cdc10000000a6075b6010000001871270e0100000012cd31bc0100000012cd31bc010000000e19e54d010000000875effb0100000005a3f552010000000875effb0100000005a3f55201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,3,2,111],⟨[0,1],[]⟩⟩,[(40920,.height 7),(2678,.vote 4 6),(6909,.successor 1),(25437,.gap 4 6),(5527,.nested 5 6),(15482,.successor 6),(3046,.slope 1 2)],0x1000000247367b8c10000001f1b037e810000001ce95793710000001a19c4d6410000001d465e0b610000001c2249186100000019f8d9686100000017210a7021000000118a4051710000000ebab13dc10000000e99c226610000000bc1f6d7a10000001bbf7da70100000016be3d2a0100000018e7b42d01000000138d1063010000000b5f25e80100000008875c6e0100000025c0e953610000001fa2da122100000019ac6afc710000001a5cb4368100000014c10954410000000d4d4ce5a10000000a12aed281000000183340dd0100000012f3d3df0100000013381d8f810000000e36dd128100000008875c6e0100000005af92f40100000005af844e01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,5,3,2,119],⟨[0,1],[]⟩⟩,[(19730,.height 7),(18186,.vote 4 5),(5777,.gap 3 6),(13608,.both 4 5),(28154,.nested 5 6),(14546,.successor 6)],0x10000001aa1214101000000161fba6a01000000091b7ebac10000001184840f410000000816084a810000001224c6378100000006a37310010000000e2c09cb0100000004aa1ff5010000000870f85201000000034bd2390100000005c81a900100000008791299010000000677baf7c1000000057244878100000003ffaf4d0100000002065c320100000000a80e76010000001dd327510100000018c74e950100000013a1a6554100000014425680010000000fc1f6434100000009f35b930100000006c940a4010000000a79667d2100000007dede6f8100000006fddc80810000000500d56101000000030ffde7810000000128a18001000000014a900601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,2,127],⟨[0,1],[]⟩⟩,[(18409,.height 7),(20959,.vote 4 5),(5003,.gap 3 6),(13065,.both 4 5),(27815,.nested 5 6),(14750,.successor 6)],0x10000001a3193981100000015d16a522100000008902a3f51000000113c593fb100000007bc021de100000011d3f1bd210000000657eeec310000000de7723fe10000000453aca79100000007f09d86210000000321e3679100000005a08e242100000007cfd646c100000005ea7946c1000000051651255100000003b23df3a100000001adfbaf01000000007c326f010000001cbe768a6100000017ff5f827100000013037aebb1000000139b1369210000000f4fa629e10000000958d17021000000064ae68a2100000009380a30c100000006f3bf6ec1000000061f974d51000000045c9659a1000000025854150100000000d15ea201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,2],⟨[0,1],[]⟩⟩,[(10704,.height 7),(7333,.vote 1 2),(256,.vote 3 4),(19683,.vote 4 5),(22267,.vote 5 6),(16848,.vote 6 7),(308,.successor 2),(2829,.both 3 4),(5557,.both 4 5),(6548,.nested 5 6),(7668,.nested 6 7)],0x10000000b8f41fbf10000000a6f730f9100000007ab82e78100000008ddb83ec100000009681e1ab10000000824edf4f100000006089d405100000006c974d18100000005fae5867100000005c4df4d9100000004345ba711000000041277ac2100000005feb0c9610000000522180391000000044c4e6d810000000364b462910000000364bea5e10000000209389e01000000063ff7f4c10000000522155af1000000044c5317e10000000364b22b61000000030ddd13e100000001b255b02100000003bb8b62010000000318d81291000000024315cf8100000001b2546f1100000001b25eb26100000000adb8a80100000007d3ca5ff1000000070ad7c79100000005cff94ac100000005172f00f100000004129231810000000364d9019100000002094db42100000003bb9db1810000000318ee0b9100000002432bc88100000001b266be9100000001b27101e100000000adc74e010000000453ba8f91000000036fbfb9c100000002b6f56ff100000002093c478100000001b266be9100000000adbf1821000000024a7d473100000001bd61fd71000000010497b3a100000000adbe174100000000adc64d21000000000000000,0xca0353a6865421ca991020000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,3],⟨[0,1],[]⟩⟩,[(9775,.height 7),(12007,.vote 1 2),(344,.vote 3 4),(21229,.vote 4 5),(22191,.vote 5 6),(13534,.vote 6 7),(281,.successor 2),(2583,.both 3 4),(5074,.both 4 5),(5979,.nested 5 6),(7002,.nested 6 7)],0x10000000a2d77bf01000000098aca87110000000705f5fee1000000081d887961000000091bab3c3100000007700f76310000000582b4e1010000000632c2f32100000005761d43110000000544c0dfe100000003d70d8a6100000003b812cbc100000005797855b100000004b4d1408100000003ecd245c1000000031961e30100000003196300f100000001dc0bad0100000005b82cba3100000004b4b8994100000003eccbee0100000003194d57a100000002c9fc68b1000000018ca89931000000036889be8100000002d8c1ea010000000210d53ec1000000018caa7041000000018cab8e31000000009eac1e0100000006716df111000000055381f26100000004a608ef3100000003b8127b2100000003196676e100000001dc0e71c1000000036892e64100000002d8cce6810000000210e03b41000000018cb39801000000018cb4b5f1000000009eb3710100000003f6a02d1100000003280de6e1000000027a94e3b100000001dbf82821000000018ca5dc61000000009ea78fc1000000021aa97dd1000000019b6aff8100000000edf1fc51000000009ea908a1000000009ea9ed61000000000000000,0x6a0769d9a3aa48ed4c881000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,5],⟨[0,1],[]⟩⟩,[(8919,.height 7),(28886,.vote 1 2),(444,.vote 3 4),(23879,.vote 4 5),(13681,.vote 5 6),(5620,.vote 6 7),(2268,.both 3 4),(4225,.both 4 5),(5079,.nested 5 6),(6999,.both 6 7)],0x100000008e0dffa5100000008226658d100000006cb3878c10000000725ed641100000007cb61b481000000064ecef28100000005522fcc710000000570f6930100000005139830b100000004a00d0dc1000000039cdebdf10000000343c93b010000000457d107f10000000427cdc8210000000317ed3f4100000002b87b399100000002b883b18100000001a1e5a22100000004e85c07210000000427c7ac610000000350a83c4100000002b87622710000000272db5c81000000015c3cd0e10000000300d73fb10000000285e8260100000001aec8b5e1000000015c3bdd21000000015c445511000000008b4c8b610000000412b9bfe100000004b314f0e100000002df5759410000000343c4658100000002df5e1fa100000002b88125f100000001b552d62100000001a1e398e10000000285e82601000000015c3bdd21000000015c445511000000008b4c8b6100000002cb89091100000001a1dec361000000015c41c981000000008b4a8221000000016f4ec3c1000000008b49bf21000000008b508581000000000000000,0xd4080010100cd86b1000200000000200001200000000081800008310240000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,7],⟨[0,1],[]⟩⟩,[(7163,.height 7),(28972,.vote 1 2),(851,.vote 3 4),(23466,.vote 4 5),(17652,.vote 5 6),(6983,.vote 6 7),(1821,.both 3 4),(3393,.both 4 5),(4079,.nested 5 6),(5621,.both 6 7)],0x1000000072f8ba431000000069691f0e1000000054eed7be100000005d2de82a10000000642997e910000000510ed8a910000000416c14c51000000045ebefde100000003f81f52b100000003b6e8a35100000002cf27a391000000029f3eaac1000000037cf0b8b1000000036b8f21e1000000027c0ee6c1000000022f608d61000000022f597e61000000014f9f64610000000400eccad1000000036b8ec7e100000002a99ee901000000022f60426100000001f76852110000000117af58d100000002795de961000000021befbd810000000159ffdea10000000117b10f110000000117aa0011000000006fdfcc2100000003db6f6c11000000029f3fcd61000000022f5958e1000000014f9f4661000000021befbd810000000117b10f110000000117aa0011000000006fdfcc210000000253e021a1000000014fa069010000000117a9da91000000006fdfae21000000013c30ee51000000006fe10cc1000000006fdb6721000000000000000,0x28000000100e73351d58846a1000001c0000000000000200005a7000000000002000001335a31a9840000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,9],⟨[0,1],[]⟩⟩,[(7338,.height 7),(24964,.vote 1 2),(5924,.vote 3 4),(26139,.vote 4 5),(17282,.vote 5 6),(7690,.vote 6 7),(78,.successor 2),(2117,.both 4 5),(3325,.nested 5 6),(5143,.both 6 7)],0x100000008677eab7100000007bed55ff1000000070c75d5b100000007087797010000000802aaf7810000000644b0e4210000000569af2a31000000053ea4630100000003a9a3d391000000033b509d1100000003abbaf4b10000000332971c8100000003b8da672100000003703f2d21000000035193be9100000002aa1cedd100000001c2780e1100000001a41d4a2100000004365c1a4100000003b8b826b1000000033bdd10b1000000028efb55f100000001b111efb10000000155061fc1000000023fffa3c10000000201273f0100000001c317b7d10000000155018be100000000c7369cb100000000933a956100000004d8e8c1f100000003ae2943f100000002d3278a0100000002f1ba0d8100000001a86de9e10000000178e75c6100000001a2bc06d1000000013a0a7861000000007da81f6100000001f65cd6210000000178c1af61000000007d971da100000000bc630c11000000007d937421000000000000000,0xc000280000000336689a689490400080300000000000003000000844400000000001810000020d04020000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,3,11],⟨[0,1],[]⟩⟩,[(6557,.height 7),(22836,.vote 1 2),(5278,.vote 3 4),(26417,.vote 4 5),(20942,.vote 5 6),(8443,.vote 6 7),(70,.successor 2),(1892,.both 4 5),(2971,.nested 5 6),(4595,.both 6 7)],0x1000000078210cfa100000006eb5cd091000000062aae7b01000000064827c58100000007151c8ec10000000599e95cc100000004af89068100000004afbb0ea10000000345df2e4100000002e34be931000000033463920100000002db79ed6100000003539e989100000003129ec74100000002f7488a1100000002618f3b61000000019294875100000001776f4aa100000003c3a123b100000003534a203100000002e3c4ff510000000249408eb1000000018300d8c10000000130bce6510000000202d5cfb100000001ca9836b100000001932c80510000000130c17a3100000000b20ffa710000000083977ce10000000349bfaad100000002a15d1b210000000150b376c1000000017629be51000000011894833100000000704050e100000001c0de8fc100000001509c2881000000007032d50100000000a85f7b410000000070367e81000000000000000,0x38800000a0b9cd6cd5a660e8c4d3492080000c00e000804000000000000000c00008919180000000000000c000046506088800000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,13],⟨[0,1],[]⟩⟩,[(5701,.height 6),(2289,.height 7),(30347,.vote 1 2),(5522,.vote 3 4),(27697,.vote 4 5),(16895,.vote 5 6),(6003,.vote 6 7),(2133,.both 4 5),(3412,.nested 5 6)],0x1000000086f202b1100000007a76b7a210000000723ffe0b100000006effd31f100000007e3fc9961000000061acb9561000000056eb20431000000051dcb846100000003de059f110000000353577d21000000039c887c110000000311da5a2100000003e0cb3f9100000003743895d1000000033323f4c1000000028ef1912100000001ca6bf5010000000188eed201000000045ecc49c100000003d665f0c1000000034a6c4671000000028ee9587100000001b492a53100000001476d92a10000000283cecd31000000020c057e5100000001c187521100000001477fe22100000000c47769010000000082fa460100000003214bc9310000000311e26c6100000001d21c87110000000188eb882100000001477fe2210000000082fa46010000000188f39a610000000082f6fc21000000008305a221000000000000000,0x22800000000019b34d2500400400000000310000085a040c000000000018c8000002a4d24a4868040200800003000600000000300006000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,3,15],⟨[0,1],[]⟩⟩,[(6847,.height 7),(26522,.vote 1 2),(5511,.vote 3 4),(26206,.vote 4 5),(17644,.vote 5 6),(7492,.vote 6 7),(1921,.both 4 5),(3074,.nested 5 6),(4784,.both 6 7)],0x100000007d7a27e510000000737d3bba1000000067efb949100000006988ed091000000074e4a696100000005c6808f6100000004ef1d76f100000004ec9ef8e1000000037207ba5100000003092ecaa1000000035f3f5951000000030075c8a1000000038d7fafb1000000033ac3957100000002fe061b3100000002805f868100000001a7244201000000018a4c82010000000407652e41000000037f3a124100000003062cdf1100000002674711910000000196df83f100000001403e21c1000000024e0d3b5100000001e220be1100000001a4172931000000014034fa0100000000bb20f601000000008a2a780100000002c3f518e10000000161f660a10000000126f55a810000000075f7920100000001620e62e10000000076073ca10000000075ffe9a1000000000000000,0x620000000003333269a4a48200020180000000000060000084a0010000000001800000213412018000000000200000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,3,21],⟨[0,1],[]⟩⟩,[(3630,.height 6),(3827,.height 7),(24966,.vote 1 2),(4614,.vote 3 4),(26881,.vote 4 5),(21793,.vote 5 6),(10728,.vote 6 7),(69,.successor 2),(1879,.both 3 4),(1614,.nested 5 6)],0x10000000883ef156100000007c00e999100000007a602cc310000000712f5c12100000007358c7f3100000005f26cc53100000005ef760d710000000545525d61000000062bd66011000000053f6878f100000004b4e7cf8100000003eb1a6f0100000002e834a56100000002ae82d1210000000201628fb100000001c7aff3c10000000343ed4fb1000000022952640100000003cf37a911000000035bcc70a10000000274f114b10000000201844ce100000002a2c4609100000001a207fdc1000000020172c51100000001c7c02921000000011a9d69b100000000e0e93e6100000001a200c93100000000dafb920100000002bfe818110000000240f7f9f100000001b6775081000000015a27b90100000001207862b100000000735b4001000000012093d9f1000000007371390100000000736b7561000000000000000,0x40000006580000004080000080000000000001000000000000000040000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,23],⟨[0,1],[]⟩⟩,[(3430,.height 6),(3615,.height 7),(16519,.vote 1 2),(8060,.vote 3 4),(30765,.vote 4 5),(22156,.vote 5 6),(12092,.vote 6 7),(65,.successor 2),(1775,.both 3 4),(1524,.nested 5 6)],0x1000000080b7a036100000007526907910000000739ddb83100000006aee9f52100000006cf93ed31000000059e4e8331000000059b897b7100000004fac8aa6100000005d48cae9100000004f52ecff1000000047258040100000003b3af6c0100000002bf1238a100000002889f226100000001e5038b3100000001ae8d11c10000000315bf3771000000020ac42001000000039900c391000000032c09a7210000000251f62b3100000001e4f84861000000027d552291000000018ad2380100000001e4fbab9100000001ae853221000000010af2593100000000d4751961000000018adaaff100000000ceda1a0100000002213374f10000000147211e0100000001109df671000000006d0fec0100000001108ba6f1000000006d014601000000006d080c61000000000000000,0x400000019932120008000004002480000050092100000000000000000000000000000010000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,3,29],⟨[0,1],[]⟩⟩,[(4393,.height 6),(2440,.height 7),(27576,.vote 1 2),(4542,.vote 3 4),(31094,.vote 4 5),(20752,.vote 5 6),(7250,.vote 6 7),(1952,.nested 5 6)],0x100000007c31f9d01000000070d9772010000000708c1a701000000067d1c240100000007412d030100000005ba303d010000000582575d0100000004e8bba201000000044129af01000000038ba1840100000003fb5a97010000000345d26c01000000029741b3810000000251729b81000000022e87660100000001e8b84e0100000001e8b84e0100000001a2e9360100000003c7a7ba010000000345b5200100000002ba16f001000000022e78c00100000001d164a001000000015d0b780100000001a2da9001000000015d0b780100000001173c600100000000d16d480100000000d16d4801000000008b9e30010000000212b0ef0100000001a2f7dc01000000008bacd601000000008b9e3001000000000000000,0x80000002a49280dd98000200000000000200001224600000000000200000448212201000000001002000000400200000000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,3,31],⟨[0,1],[]⟩⟩,[(4203,.height 6),(2335,.height 7),(26633,.vote 1 2),(4541,.vote 3 4),(31529,.vote 4 5),(21059,.vote 5 6),(7832,.vote 6 7),(1868,.nested 5 6)],0x10000000772edd40100000006c53c7f0100000006bb90e901000000063dc7fb8100000006f1028d01000000057ae711010000000545756d0100000004b27cea01000000041227fe01000000036476a90100000003cf59f1010000000321a89c01000000027aa57b810000000237d76e81000000021670680100000001d3a25b0100000001d3a25b010000000190d44e0100000003a393e3010000000321a89c01000000029c0c8201000000021670680100000001bd5dac01000000014e0641010000000190d44e01000000014e064101000000010b38340100000000c86a270100000000c86a270100000000859c1a010000000190d44e0100000000859c1a0100000000859c1a01000000000000000,0x100000002649248489208002060000000000002000012ba30000000000000c0000210d00448a010010000080000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,35],⟨[0,1],[]⟩⟩,[(5249,.height 6),(10476,.height 7),(16420,.vote 1 2),(39911,.vote 4 5),(9247,.vote 5 6),(533,.successor 2),(4889,.both 3 4),(9605,.both 4 5),(3672,.successor 5)],0x10000000ea37af9710000000d785e87d10000000a0bca5f410000000b51b6eb810000000caffb01b10000000a2570ebb1000000079a3a44d10000000862e5a001000000079a3abeb100000007a97a4bc1000000050fba4e1100000004dde3472100000009e831235100000008d207016100000006e320e7e100000005ccfbb72100000005ccfc6df1000000035e1905810000000830cb1cd100000006a050538100000005740a53b10000000447abdb0100000004246d59c100000001ef03282100000006e314d92100000005cced3f11000000046e9b8f81000000035e0c5e71000000035e0cf6c1000000018553f8010000000673dbf2a1000000054775c41100000003e924148100000002eed377f100000002eed41041000000012c59a60100000003e9159c7100000002eec7693100000001c2816961000000012c4f86c1000000012c5000a1000000000000000,0x3a00000ed7732764d23dd9c65b2691d220000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,3,39],⟨[0,1],[]⟩⟩,[(5184,.height 6),(9352,.height 7),(18761,.vote 1 2),(34925,.vote 4 5),(10742,.vote 5 6),(3044,.both 1 2),(4829,.both 3 4),(8997,.both 4 5),(4168,.successor 5)],0x10000000ccfd599f10000000c21c4a6d10000000b4b4d23410000000b020b18410000000b42f0517100000008fde53a71000000089264ec51000000081c75c78100000008714f5e910000000756acc5810000000571d3709100000004a28a18210000000848e64e91000000081c6e272100000005d11576710000000536db62e10000000536d53eb100000002e593c00100000006eaede6d1000000065f851841000000045b5f3a71000000040e40878100000003dcc8458100000001bcf6582100000005d11475910000000536d9e1910000000332b443f100000002e5979d1100000002e5927ee10000000128a180010000000536d9e19100000002e5979d1100000002e5927ee10000000128a1800100000002e5965bf10000000128a497410000000128a07f21000000000000000,0x78000039aee63623b13589a26400000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,3,43],⟨[0,1],[]⟩⟩,[(5776,.height 6),(8357,.height 7),(16064,.vote 1 2),(9605,.vote 3 4),(40232,.vote 4 5),(11609,.vote 5 6),(205,.successor 2),(5572,.both 4 5),(2581,.successor 5)],0x10000000efdb3e6410000000dc4c790810000000be18947610000000c42d82d610000000e2dbad4810000000af94d888100000008fdc4a1c1000000090984258100000006f7580e0100000006747e7d2100000005c95e0b410000000529feca8100000008d2a3fa41000000082d4b31810000000719f0274100000005cf5218c1000000044daf4001000000033a43700100000007f58160810000000718d2ad6100000005cf4808810000000484bf55810000000294fa5d2100000001efbb5a8100000005cf6ec741000000052a195941000000044dc5a201000000033a4d5ca100000001efc21001000000014a816001000000044dc5a201000000033a4d5ca1000000014a81600100000001efd4ae41000000014a895081000000000000000,0x28000034ec9a23b2a8d92691a29221c00000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,3,47],⟨[0,1],[]⟩⟩,[(5677,.height 6),(8126,.height 7),(17734,.vote 1 2),(8737,.vote 3 4),(39612,.vote 4 5),(12376,.vote 5 6),(5288,.both 4 5),(2450,.successor 5)],0x10000000e93dbb1810000000d5a2a87010000000b9d8ad7410000000beec938410000000dc89d41010000000ab2ccdf0100000008e1c4fd8100000008e1cc580100000006df780101000000065822d54100000005b5b73a8100000005135088010000000973da26610000000809295c01000000075b42e2f100000005b5ab0a81000000043ab26901000000032c07a38100000007a462380100000006db6c8041000000059f7027010000000470db370100000002899d4b4100000001e736950100000006106b738100000005133a9681000000045a919ac1000000032c018f4100000001e72ccc010000000144c88801000000032c13dec10000000144d72e010000000144d25101000000000000000,0x18000034ec9a23a54349348c211300000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,55],⟨[0,1],[]⟩⟩,[(4861,.height 6),(9222,.height 7),(16719,.vote 1 2),(56660,.vote 4 5),(7844,.vote 5 6),(166,.successor 2),(4528,.both 3 4)],0x10000000d3716b4010000000bb2711c010000000c3e4f1b010000000aab6422010000000a9c4e92010000000911491501000000094fb8148100000007fb3045010000000a99849b0100000008ab1429010000000761d1f20100000005cee6f90100000007017fb40100000006768bac0100000004d53e6f0100000004458220010000000659f5c80100000003ef4b6e8100000006e4eb83010000000652cbea0100000004b8b0dd01000000042dab14010000000568a1ff01000000031787d60100000004d53b9f0100000004457de80100000002a900f901000000021dfb300100000003ef47ea81000000020fafe40100000002b75b9f010000000116260e010000000116233e01000000000000000,0xc0000004d2349112000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,3,63],⟨[0,1],[]⟩⟩,[(5804,.height 6),(5804,.height 7),(18108,.vote 1 2),(8269,.vote 3 4),(48510,.vote 4 5),(13505,.vote 5 6)],0x10000000c998bbf010000000b4d7037010000000bacf7c8010000000a60dc40010000000bacf7c8010000000914c0b8010000000914c0b80100000007c8a5300100000007c8a53001000000067c89a801000000067c89a80100000005306e2001000000062982c601000000058375020100000005306e200100000004530670010000000453067001000000033e44d40100000005306e2001000000048a605c0100000003e4529801000000033e44d401000000029837100100000001f2294c0100000003e4529801000000033e44d401000000029837100100000001f2294c0100000001f2294c01000000014c1b8801000000014c1b8801000000000000000,0x5c0000000269184308843000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,3,67],⟨[0,1],[]⟩⟩,[(6724,.height 3),(33034,.height 7),(898,.vote 4 6),(5737,.successor 1),(8441,.gap 3 6),(15165,.gap 4 6),(12132,.nested 5 6),(17869,.successor 6)],0x10000001ffd1778810000001e85c10b81000000183759b1010000001931934f0100000014d39a2301000000153d33d401000000116fda9501000000110a45f181000000116fda9501000000110a45f1810000000aa85b79010000000a04386e0100000017299cf50100000012a49d8d010000000ef078f1010000000b7fe0d0010000000b4c7e840100000005159f55010000001b1dfc700100000017ba3ce20100000012a49d8d010000000f40ddff010000000f40ddff0100000008795ee30100000012a49d8d010000000f40ddff010000000b4c7e840100000008795ee30100000008795ee3010000000363bf8e0100000012a49d8d010000000f40ddff010000000b4c7e840100000008795ee30100000008795ee3010000000363bf8e010000000b4c7e840100000008795ee30100000005159f55010000000363bf8e010000000363bf8e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,3,71],⟨[0,1],[]⟩⟩,[(6657,.height 3),(33333,.height 7),(5837,.successor 1),(8619,.gap 3 6),(15276,.gap 4 6),(12221,.nested 5 6),(18058,.successor 6)],0x1000000202e0123610000001eb8ef28210000001862dc9b81000000195ba0144100000014f8c31381000000155fd7a041000000118eb0de810000001125e66461000000118eb0de810000001125e664610000000aba8c74810000000a139625410000001754d0870100000012c7607a010000000f05e83f010000000b618f95010000000b618f9501000000051f1053010000001de043eec100000017e69f7e21000000140f3e31410000000f5d6269410000000f5d6269410000000889321861000000140f37c8a10000000f5d5ceb010000000bf33fb98100000008892d848100000008892d8481000000036a0ae2010000000f5d78624100000008894467e100000008894467e1000000036a1d318100000008893fd401000000036a198801000000036a198801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,3,75],⟨[0,1],[]⟩⟩,[(39616,.height 7),(2003,.vote 4 6),(2085,.successor 1),(20850,.gap 4 6),(16680,.nested 5 6),(18765,.successor 6)],0x1000000231bdfff01000000217a47b3010000001bbae274010000001b61594f810000001d488754010000001f25ba6a01000000189f741501000000190ccc06810000001268bbf601000000122d0da4010000000f4d4d97010000000f119f4501000000174d6ee10100000012a45ba20100000014c14217810000000ffb8a1501000000095235240100000006fda7db010000001fd896fd0100000019a1ed840100000019a1d3e18100000014f8cb9f010000000f88ed43010000000ba6b01d810000001431fe11010000000f88ed43010000000f88e861010000000ba6b01d8100000006fda7db0100000004a91a92010000000f88d268010000000ba69dce0100000004a90bec0100000006fd91e20100000004a90bec01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,79],⟨[0,1],[]⟩⟩,[(39697,.height 7),(1803,.vote 4 6),(2089,.successor 1),(20893,.gap 4 6),(16714,.nested 5 6),(18804,.successor 6)],0x1000000232e555681000000218be4fa010000001bc95c82010000001b6fbf39410000001d57c994010000001f3620698100000018ac47c6010000001919faa8c1000000127258e60100000012369844810000000f55442a010000000f198388810000001759b14e8100000012ae282d810000001503ecbe010000000ff8423d01000000095715eb810000000701515b010000001fe941588100000019af40c5410000001b6f8dc9010000001503bd22810000000f90fb07810000000bacbb5b41000000148c3b24010000000f9106040100000010584651010000000bacc48301000000070142b50100000004ab81ce010000000bacbb5b4100000004ab7a7b0100000004ab81ce01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,3,87],⟨[0,1],[]⟩⟩,[(35696,.height 7),(5777,.vote 4 5),(5923,.vote 4 6),(1879,.successor 1),(18787,.gap 3 6),(15030,.nested 5 6),(16908,.successor 6)],0x10000001f803abfc10000001e07f6494100000019560a06810000001b99b7da41000000141649c80100000015a85cb08100000011dce32e01000000124a57cf41000000162fc28e0100000016922c09410000000dc9b384010000000d93e6528100000014387a390100000011ca3bca010000000bd279d50100000009643b66010000000dff5fc001000000064c879e010000001b2215a1c10000001871205741000000124a7c6e410000000ea4c3d68100000012e5a1d6810000000a7f9bf44100000010cc2cba010000000dff70d70100000008661db001000000064c9644010000000a7f92cc8100000004330ed8010000000a7f89a4c100000004330785010000000433003201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,3,95],⟨[0,1],[]⟩⟩,[(31466,.height 7),(6125,.vote 4 5),(35439,.vote 4 6),(17980,.nested 5 6),(8990,.successor 6)],0x10000001f024f08010000001cffde41010000001a7916150100000018e3b2c9010000001bfcc759810000001a7cd31d0100000017f60af1010000001660a7a501000000161abb410100000014184a7a0100000012c14fbe0100000010bedef70100000011954dfc010000000f1242d8010000000f1242d8010000000c8f37b4010000000a0c2c90010000000789216c0100000018a90c2301000000157e26b86100000015bfdd8901000000116e1bce0100000010bedef7010000000c8f2564810000000c8f37b4010000000a0c2c90010000000a0c2c90010000000789216c010000000789216c010000000506164801000000050607a201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,3,99],⟨[0,1],[]⟩⟩,[(4640,.height 3),(33229,.height 7),(314,.vote 4 5),(9659,.successor 1),(11202,.gap 3 6),(15843,.gap 4 6),(7727,.nested 5 6),(17386,.successor 6)],0x10000001b806ffd610000001a820734a1000000178ea006e100000015c9531ae10000001404272461000000123eda386100000010799bf2610000000eb450db2100000010798d4c610000000eb44235210000000964858e61000000079f3e20a10000001832a132010000001379eb43810000000f585b2e010000000bcdcffc010000000bcdba0301000000054fd0cb010000001ad25f23410000001703da358100000012331363810000000e64921f410000000e52848a4100000007787e63810000001379eb43810000000fef5c68010000000bcdcffc0100000008da5bfd0100000008da49ad81000000038a8b32010000000bcdba030100000008da49ad81000000054fd0cb01000000038a8b3201000000038a7c8c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,3,103],⟨[0,1],[]⟩⟩,[(33151,.height 7),(546,.vote 4 5),(16576,.gap 3 6),(16576,.gap 4 6),(16576,.successor 6),(16576,.slope 1 2)],0x100000015f5bb695100000015f5c2bc510000001814eea801000000163ab7bb010000000768be68010000000e8cd8625100000010abfcfb010000000ed1c60e0100000010abfcfb010000000ed1c60e01000000094312a1010000000768dbb4010000001343f0a901000000146080ce010000000bdb064f010000000c598425010000000c59842501000000058ea4c70100000013696e5101000000146080ce010000000c0083f7010000000c78c231010000000c59842501000000058ea4c70100000010ac07f78100000010ac1a470100000009431d9d81000000094324f081000000094324f08100000003b46dda01000000094337400100000003b47c800100000003b47c8001000000000000000,0x10800,4⟩,
  ⟨⟨[0,0,1,1,5,3,3,107],⟨[0,1],[]⟩⟩,[(35735,.height 7),(3990,.vote 4 6),(8956,.successor 1),(418,.successor 2),(11361,.both 4 5),(10776,.gap 4 6),(15585,.nested 5 6),(13181,.successor 6)],0x10000001d56accba10000001c64f48c3100000019d4e9fec1000000175a5735710000001c3a36962100000019b4f87661000000172f9b52f100000014aa5b1fa10000000fbfcfc9210000000d4538d8b10000000d1a811d510000000a953cc2e10000001934f77951000000142a54e32100000016afad61d100000011a50acba10000000a152c0781000000078fe1f0010000001db82af47100000017ac2276710000001883b236310000001323aaa9c10000000c95a1db61000000099040332100000015d87654b100000010cdd6447100000010cde6f2c10000000c9a60c301000000078fd34a01000000050a8cdc01000000078fe22ed1000000050a8d59a1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,3,3,111],⟨[0,1],[]⟩⟩,[(35810,.height 7),(4324,.vote 4 5),(8937,.successor 1),(11935,.both 4 5),(10001,.gap 4 6),(15996,.nested 5 6),(12998,.successor 6)],0x10000001d84ea53210000001c83754f510000001a1e473911000000179c53d5510000001c58cce3f100000019cc32a7b10000001771ad0b2100000014e5112db10000000feba3a6b10000000d69ad00910000000d3f0978c10000000ab26a58f1000000194c516bb100000014653192e1000000163335dbf100000010ff14f5910000000a328e008100000007a5e996010000001ecacda73100000018cf9f55310000001a28251011000000144b31a1010000000cb1ddbe7100000009a55c946100000016334a5df100000010ff260c9100000011a685f2410000000cbf5ec67100000007a5f83c0100000005195028010000000519621061000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,5,3,3,119],⟨[0,1],[]⟩⟩,[(34699,.height 7),(22815,.vote 4 5),(6131,.successor 1),(20415,.gap 3 6),(4905,.nested 5 6),(11035,.successor 6)],0x10000001bce5f296100000019fbd4f52100000018d7ebf421000000168fc20e210000001323af272100000010db903da100000010db9df9410000000e9381cee1000000156bce10a10000001323a9a8e10000000c4b7e5ca10000000a0364f1610000001542777c0100000012cbed07010000000c22366e0100000009ababf9010000000fb1b9990100000007352184010000001d77f5a98100000018ff78c541000000134b46f4c10000000ff6d407010000001223fdb1c1000000094dee2b81000000146e59ba01000000108aaf97010000000a9421400100000007ef18f0010000000c50c69881000000054a10a001000000049027da01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,3,127],⟨[0,1],[]⟩⟩,[(28097,.height 7),(48304,.vote 4 6),(23599,.vote 5 6)],0x10000001c42c12b01000000191ee49801000000191ee4980100000015fb080501000000191ee4980100000015fb08050100000015fb08050100000012d72b720100000015fb08050100000012d72b720100000012d72b72010000000fb34edf0100000015fb08050100000012d72b720100000012d72b72010000000fb34edf010000000c8f724c01000000096b95b90100000012d72b72010000000fb34edf010000000fb34edf010000000c8f724c010000000c8f724c01000000096b95b9010000000fb34edf010000000c8f724c010000000c8f724c01000000096b95b901000000096b95b9010000000647b92601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,5],⟨[0,1],[]⟩⟩,[(945,.height 3),(7328,.height 6),(24818,.vote 1 2),(8023,.vote 3 4),(30540,.vote 4 5),(25652,.vote 5 6),(173,.both 1 2),(880,.both 4 5),(1640,.both 5 6)],0x1000000080cb46131000000072a9fee41000000073738dd610000000675e9130100000006f4946a61000000054fd0242100000005489cb7410000000487542f01000000044d550c2100000003710a6301000000039013572100000002ced211010000000323282fa1000000025aadd7010000000265eb2aa100000001b87a350100000001b8839501000000014c5e0901000000015f91b4e1000000014470ef0100000000bd5397c100000000a23a140100000000b44cf451000000008732f64100000000512840a1000000003615ff0100000000a22ef20100000000360e1601000000003612c601000000000000000,0xcb240631000000748800007258e000c000600002,8⟩,
  ⟨⟨[0,0,1,1,5,3,7,2],⟨[0,1],[]⟩⟩,[(8295,.height 7),(24806,.vote 1 2),(649,.vote 3 4),(22916,.vote 4 5),(12291,.vote 5 6),(13311,.vote 6 7),(2146,.both 3 4),(3998,.both 4 5),(5597,.both 5 6),(5991,.nested 6 7)],0x100000008bdb3586100000007be37a2b1000000061d46fff100000006cd8777f1000000075c52eb4100000005fc79ad4100000004c0c2276100000005263676a100000004a3a10a7100000004607a73f1000000034711e9610000000316ede72100000004b11ee18100000003f87cf2d100000003276cf43100000002931671810000000293192291000000018b753fa100000003f89a4b0100000002932ee5b100000002514232b100000001499b41d1000000026d0e136100000001498f620100000001499213110000000083d6000100000005e89a5861000000052b09a2b1000000047c4477f100000003ab36ad410000000316de76a100000002930d73f1000000018b6be72100000002e3b1e181000000026cfaf2d1000000019beaf43100000001497f718100000001498222910000000083c93fa100000002af041941000000018b82b7c100000001499654e10000000083d967e100000001656495910000000083cfe8010000000083d20f41000000000000000,0x7d00d06509482c8020008000000000000100000000000300800000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,5,3,7,3],⟨[0,1],[]⟩⟩,[(8086,.height 7),(27702,.vote 1 2),(568,.vote 3 4),(23466,.vote 4 5),(11739,.vote 5 6),(11152,.vote 6 7),(2092,.both 3 4),(3898,.both 4 5),(5456,.both 5 6),(5841,.nested 6 7)],0x1000000082fe142e1000000078a628b8100000005f2f64df1000000069ed3e971000000072ccbe5c100000005d5d129c100000004a2010b210000000504f2cac100000004859b508100000004442ea0710000000331d51d610000000302ef25410000000490d0205100000003dc1ba82100000003131ac0f100000002827b0e11000000028271d841000000018173c58100000003dc16a5a1000000028276e15100000002422dfca100000001412fdbd1000000025a9e9ce100000001413d84b10000000141344ee1000000008075be01000000050815d581000000045cc212710000000393bf52c100000003031bd2c1000000028292877100000001818deb4100000002cf340751000000025aba6e210000000191b986f1000000014154b31100000001414b7d410000000080884981000000029ae51131000000018182f64100000001413dcfb100000000807d58410000000159abb49100000000808845c1000000008080e781000000000000000,0x1000007d00d1a9321224100010000000000000c0200000000007006200000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,7,5],⟨[0,1],[]⟩⟩,[(2343,.height 3),(9492,.height 7),(35774,.vote 1 2),(20667,.vote 4 5),(9330,.vote 5 6),(6425,.vote 6 7),(585,.both 3 4),(3272,.both 4 5),(5591,.both 5 6),(6521,.nested 6 7)],0x10000000ad2224f2100000009936652a10000000908f6df9100000008a1f204510000000970946af10000000772eac8f100000007295f142100000006a3f533010000000695bd20e100000005a500bef100000004be34270100000003fc003a2100000005a415749100000004fafcadb100000003cbf625610000000351fca4a1000000035205f1e100000001fe0448e100000004fadf82810000000351e455f100000002fcf5b78100000001a8f6d77100000002fcf7036100000001a8f7ec0100000001a901394100000000aa00820100000005b6f4559100000005a4efbb51000000042c5ccb2100000003fbf32b0100000003edbb18e10000000351fef7f1000000026b32600100000001fdfeb42100000002fcfb27b100000001a8fb5fa100000001a904ace100000000aa0344e10000000351e44a4100000001fde95c6100000001a8f6cbc100000000a9f82a6100000001a8f7e05100000000a9f907a100000000aa0078a1000000000000000,0x1f190588800000180480000035105351010000800020002,6⟩,
  ⟨⟨[0,0,1,1,5,3,7,7],⟨[0,1],[]⟩⟩,[(8111,.height 7),(32277,.vote 1 2),(517,.vote 3 4),(23777,.vote 4 5),(10466,.vote 5 6),(7515,.vote 6 7),(2098,.both 3 4),(3909,.both 4 5),(5472,.both 5 6),(5858,.nested 6 7)],0x100000007fd157c51000000072d2a3d0100000005f594635100000006a1e48f9100000006ded3f3810000000586c2e58100000004a5dc10f100000005090a1aa1000000048954e9210000000447a9f0310000000334878391000000030571482100000004347bf06100000003dceef4f100000002c1cf15410000000284881e710000000284826a510000000182bc470100000003dcdfe7d100000002847b9381000000024404c3110000000142423ba1000000025a34ef710000000142426f3100000001423cbb110000000080eaee01000000045dc3609100000003055e62a1000000028473af310000000182b07e21000000025a2e2af100000001423ccb7100000001423717510000000080e66b01000000029a9cea110000000182ab21a1000000014233a3b10000000080e3a821000000015863c5c10000000080e3d1610000000080df4141000000000000000,0x107d0014b32080080000000001c032640000000000103e801aacc9520060000001800000001820000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,5,3,7,9],⟨[0,1],[]⟩⟩,[(1155,.height 4),(6241,.height 7),(26701,.vote 1 2),(6599,.vote 3 4),(27434,.vote 4 5),(15715,.vote 5 6),(8495,.vote 6 7),(837,.both 4 5),(2635,.both 5 6),(4187,.both 6 7)],0x100000007faac06f1000000072e5f2ff100000006eab8d85100000006b38aa0c10000000769f038c100000005b12066e1000000053fffd63100000004dd867ae100000003899ade910000000304a45c710000000383aada3100000002f5e65b2100000003cc8259e10000000333a131d1000000031075d081000000027799eb8100000001a42110b10000000183c71581000000037a0e254100000002618409010000000193708841000000013bc7e6d100000001dedbf441000000013bcde60100000000b919d2f1000000008723dde10000000482aaf4710000000350ff007100000002dfde6fc100000002c0f7036100000001aaad51a100000001607ac181000000017b0a36e10000000125c040d100000000757f59c1000000016078f62100000000757c0e01000000007580da21000000000000000,0x20000c1999274d594904002001400000000000006000213405488000000000000180a00d26924920c010080000020040000000002000c080000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,7,11],⟨[0,1],[]⟩⟩,[(6162,.height 7),(26046,.vote 1 2),(6146,.vote 3 4),(26431,.vote 4 5),(16487,.vote 5 6),(10072,.vote 6 7),(1582,.both 4 5),(2948,.both 5 6),(4126,.both 6 7)],0x10000000709cde821000000066308b4c100000005e589c8e100000005f68a3941000000066f613801000000050ec98c01000000047e4ad621000000045e7db601000000032e9765e100000002c3f5422100000003170be36100000002b516e601000000035836e24100000002df1647c100000002c13d2fc100000002418cde61000000018d15d9a1000000016cdd30c100000002fe9edda10000000213d31e810000000172f9d2610000000120d5f18100000001aa5e3d410000000120c9876100000000b76d7a610000000085da84c100000002b47236a1000000024713a30100000001238757c1000000012fada18100000000f2ea9281000000006128274100000001239b2d41000000006137094100000000612d1ac1000000000000000,0x18c01c199944d55949040006002800000000000000000c00042680ac88000000000000000e2104349a49264180200600000000180062c800000000000c00012b2000000000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,7,13],⟨[0,1],[]⟩⟩,[(2096,.height 4),(5845,.height 7),(27407,.vote 1 2),(6733,.vote 3 4),(28206,.vote 4 5),(15903,.vote 5 6),(8056,.vote 6 7),(30,.both 4 5),(2009,.both 5 6),(3716,.both 6 7)],0x1000000084c389921000000076d50a1d100000007442f652100000006e7a29a21000000079a6bdd6100000005d4089f61000000057dabda61000000050077dee100000003b58e18a1000000031f835be100000003a78771210000000309ac452100000003f36b1e71000000034d881c31000000031eb27fe100000002880a081100000001b21f8161000000018ca78c2100000003995766f1000000027492420100000001a07b6411000000014414f35100000001eefd6a21000000014408d69100000000be8c38410000000089736481000000031324962100000002daaa4ce100000001c6739161000000016d5217a10000000130698cd10000000079c0c321000000016d6803810000000079d091610000000079c6e0c1000000000000000,0x8060ccc934d59490400000a000000000080004c020400000000004500693492490600010000000201000000001006000000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,5,3,7,15],⟨[0,1],[]⟩⟩,[(6459,.height 7),(26467,.vote 1 2),(6228,.vote 3 4),(26718,.vote 4 5),(16103,.vote 5 6),(8714,.vote 6 7),(1702,.both 4 5),(3171,.both 5 6),(4439,.both 6 7)],0x1000000074ec3c2b100000006a037ea01000000062270e4a100000006399865e100000006a40fcee10000000532798ce100000004a9b228e1000000048c59b741000000034567c26100000002d78e6cd10000000330f36d2100000002cc6fbd41000000037afeb02100000002fc11d5a100000002c6dec4c10000000255057e710000000192dbdbf1000000017511e101000000032a029f41000000022fe15df1000000017d2dec31000000012a81d28100000001bc14b411000000012a80916100000000b6b669b1000000008641236100000002735529c10000000139ac5321000000010562a60100000000688f9a410000000139a65b0100000000688d1ea100000000688c1dc1000000000000000,0x300a0ccca92a949040004028000000000018004268452200000000000001880249a924906002020000000200c0000000040002b200000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,7,21],⟨[0,1],[]⟩⟩,[(3861,.height 6),(3861,.height 7),(27790,.vote 1 2),(4390,.vote 3 4),(28360,.vote 4 5),(17310,.vote 5 6),(10565,.vote 6 7),(1931,.both 3 4),(1931,.both 5 6)],0x1000000089ec4283100000007c9f5921100000007df7dd4a100000007389498c1000000074b39605100000005ffdc465100000006156488e1000000055e3d3d41000000064fd0278100000005562cdb6100000004cf51a1c100000003fa830ba1000000034a75a38100000002bf51b1e1000000023872cec100000001d2225aa10000000350c8a431000000023069bfe10000000371571331000000020d8e3b9100000002af3beaa100000001a86d79d100000001d23100a100000000e50552e100000001a86d79d100000000dced9e0100000002dc19af810000000250ed326100000001ca11f8c10000000163ba31a1000000012876993100000000768e83e1000000012888e8b100000000769d29e100000000769d29e1000000000000000,0x10009000009000008000000008000000000000048000008000400000000000000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,7,23],⟨[0,1],[]⟩⟩,[(3504,.height 6),(3504,.height 7),(28079,.vote 1 2),(4448,.vote 3 4),(28702,.vote 4 5),(17806,.vote 5 6),(10451,.vote 6 7),(1752,.both 3 4),(1752,.both 5 6)],0x100000007d2c639810000000711a4688100000007252db141000000068db01601000000069ea7ba810000000571e78a81000000058570d34100000004df369a0100000005ba64cc0100000004d7d84b01000000045d7d4e01000000039c5b7d0100000002fca45c01000000027e57eb010000000203fcee0100000001a71b2d0100000003024c3d8100000001fc9e9f01000000031fc5798100000001dcea5c81000000026f9b4d010000000181261ec100000001a71b2d0100000000cfde6f010000000181261ec100000000c8802001000000021a17db010000000142db1d01000000010d0bed81000000006b9e5f01000000010d0bed81000000006b9e5f01000000006b9e5f01000000000000000,0x240000090000020000000000800000000000008008402008008000400000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,5,3,7,29],⟨[0,1],[]⟩⟩,[(4166,.height 6),(2236,.height 7),(25769,.vote 1 2),(9501,.vote 3 4),(29965,.vote 4 5),(18688,.vote 5 6),(7593,.vote 6 7),(2083,.both 5 6)],0x100000007609073d100000006adc82541000000068abd69c100000005ff612e2100000006a50576610000000536b22a61000000051c6a1dc1000000047f88846100000003ee0fc5c1000000033fa8cea100000003ae16d1c100000002ffafdaa100000002a029bc41000000021fc5f1110000000237001a7100000001bfd024e100000001bfd024e1000000017fd730e100000002ffb0971100000001ffcb4e3100000001aa7de551000000013fde9b11000000013fdcc40100000000bfeadc0100000000bfeadc01000000007ff1e80100000001ee4825c1000000017fda22a1000000007ff360e1000000007ff360e1000000000000000,0x201a92480000209900000000000080120000000000000020126480008020000040800000001020000000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,7,31],⟨[0,1],[]⟩⟩,[(3872,.height 6),(2078,.height 7),(24873,.vote 1 2),(9100,.vote 3 4),(31812,.vote 4 5),(18379,.vote 5 6),(7950,.vote 6 7),(1936,.both 5 6)],0x100000006db375f0100000006350e7a0100000006147cd2010000000592f7ca01000000062cea100100000004d873dc0100000004c0069e01000000042e38c20100000003a70424010000000304ed7401000000036b906a0100000002c979ba010000000270afe20100000001f95d1881000000020ef3a10100000001a02e6c0100000001a02e6c010000000164bab20100000002c97be50100000001dba8a701000000018c5f59010000000129480d81000000012942a20100000000b25b2e0100000000b25b2e010000000076e774010000000164c35e010000000076ebca010000000076ebca01000000000000000,0x40099289a60a0040010249800840000000000200640000400000000000c014ac88410201200000040c0000000000040c0000000000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,7,35],⟨[0,1],[]⟩⟩,[(887,.height 6),(14715,.height 7),(20378,.vote 1 2),(35200,.vote 4 5),(4828,.both 1 2),(5183,.both 3 4),(9657,.both 4 5),(4474,.successor 5),(4678,.slope 6 7)],0x10000000a92c66af10000000a07e3b7310000000a71d969c1000000093395d6410000000933a5ab9100000006b6db5e910000000755e8e25100000006179e7c4100000006de7de83100000005434b6ca1000000039ac067d1000000025c685ca1000000057881daf100000006b6c2f71100000002fbb900c1000000039acdea41000000039abf7571000000011dfce40100000006d70d1841000000045a4d05410000000425313ca100000001dd8573a10000000598a8c711000000031beb0141000000031bdc8c71000000013e5142010000000598f867210000000598d4b911000000031c1e1941000000031c0fa041000000031c012b71000000013e6e8e01000000031bfc68b1000000013e6abf01000000013e5f2e61000000000000000,0xfc0e4ee4d2762961108000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,7,39],⟨[0,1],[]⟩⟩,[(904,.height 6),(14900,.height 7),(12604,.vote 1 2),(37129,.vote 4 5),(10167,.both 1 2),(5250,.both 3 4),(9782,.both 4 5),(4531,.successor 5),(4733,.slope 6 7)],0x1000000085086ec710000000865dfb7a10000000d1cb17e110000000952c57231000000086780100100000005b613a5410000000954cde0a1000000062c884c810000000862ac3a5100000005557f2c4100000004eb9be8410000000265005fc100000005e10b734100000006cde1bc6100000003313064a100000003a79d8dc100000003a78baa11000000012289710100000006eda01d310000000468a996810000000432e7154100000001e3aee7c100000005ab49a56100000003264c15c100000003263a321100000001427e980100000005ab5f9e6100000003265e654100000003264c819100000001428d3e01000000032649cbd100000001428b130100000001427cc341000000000000000,0x3f80e677269dc4cb14800000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,5,3,7,43],⟨[0,1],[]⟩⟩,[(1006,.height 6),(13860,.height 7),(15833,.vote 1 2),(9785,.vote 3 4),(39928,.vote 4 5),(6147,.both 1 2),(5695,.both 4 5),(2638,.successor 5),(5108,.slope 6 7)],0x10000000aaa383e710000000a152493110000000cf4ae5ff10000000a0f5c40610000000aeb6679c100000007650e58010000000968cb0d8100000006b624ef210000000644cb8af100000003fa7e8af100000004c52d0811000000029ca7866100000004a966b6f100000006b6267681000000034b8f998100000003fa7e8af1000000029cada401000000013ed518010000000772ae9c6100000004c863912100000002bba972f1000000020cbeb461000000057752e5f1000000036a95b8f1000000020cc4d201000000015dd88c01000000036a95eaa1000000036a95b8f1000000015dd88c01000000015dd26e61000000000000000,0xf74e01d6c9b4c86c9210c0000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,7,47],⟨[0,1],[]⟩⟩,[(1067,.height 6),(13766,.height 7),(16862,.vote 1 2),(9747,.vote 3 4),(39897,.vote 4 5),(5312,.both 1 2),(5683,.both 4 5),(2632,.successor 5),(5034,.slope 6 7)],0x10000000af8aaa5710000000a4ab10ae10000000ca9e1de210000000a11e39a410000000b12c810a10000000795595aa1000000092d54d3b100000006bb4927a1000000060f4d5d4100000004012ee8910000000498f4857100000002a420dfe1000000072e519a3100000006bb76326100000004db65ec2100000004014c349100000002a433e9010000000147211e01000000076d99b84100000004c58c54a100000002b9ff2491000000020b7e2ae100000005744787310000000368a97f91000000020b913401000000015d0b78010000000368bbcf11000000015d1a1e01000000015d15bae1000000000000000,0x1ee9c03ad936990da9210c0000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,7,55],⟨[0,1],[]⟩⟩,[(923,.height 6),(11777,.height 7),(30525,.vote 1 2),(41061,.vote 4 5),(4986,.both 3 4),(4304,.both 4 5),(1994,.successor 5),(4430,.slope 6 7)],0x100000009d56d0cc100000008b6a90ce1000000074d26a12100000007655659210000000778d6892100000005bf707d2100000004de16d54100000004b42d16410000000610503b41000000051a2b056100000002fd9e9d01000000024f81f0010000000679e738d1000000051a331201000000035ac9b821000000024f88d6410000000381c04c51000000011d2fd0010000000515d9732100000002fdd6bb4100000003fcfb356100000001cb78ab0100000003fd03420100000001cb7f914100000002fdb7075100000001324d160100000002fdb7075100000001324d16010000000132455641000000000000000,0xf4019b2680000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,7,63],⟨[0,1],[]⟩⟩,[(1005,.height 6),(11685,.height 7),(26032,.vote 1 2),(8358,.vote 3 4),(47580,.vote 4 5),(5340,.slope 6 7)],0x10000000a6677cc0100000008fb67760100000008fb677601000000077215c38100000009c7ae620100000006f18db60100000006f18db60100000005867d600100000005867d6001000000041b6d0a01000000041b6d0a0100000002b05cb40100000006759d320100000005821cc501000000041b6d0a0100000002b05cb40100000002b05cb40100000001454c5e0100000004f6b92d01000000038ba8d70100000002d620ac010000000220988101000000038ba8d70100000002209881010000000220988101000000016b105601000000016b105601000000000000000,0x1ee9c019b26820200000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,7,71],⟨[0,1],[]⟩⟩,[(22888,.height 7),(9727,.vote 4 5),(1339,.vote 4 6),(5461,.vote 5 6),(6234,.successor 1),(4967,.successor 2),(9934,.gap 3 6),(9254,.both 4 5),(17241,.both 5 6),(12954,.successor 6)],0x100000011a1f364e1000000108b4c4e110000000e91a0c1d10000000f1ce9ddd10000000e23a844010000000b8132d1610000000a67d2ade10000000a893bd0610000000b8406fe210000000a78858d8100000007132bd6210000000660d505a10000000b96252c810000000ad3211b4100000007254a04810000000697316cb10000000766c63e110000000354a77ea100000010a74a5bc10000000b1a34fe2100000009fdf58191000000058d18f2f100000009fdf0d0a1000000058d150a31000000058d11f20100000002386d94010000000b1a34fe2100000006a9566a81000000058d18f2f10000000238732e61000000058d150a310000000238700dc100000002386d9401000000000000000,0x22200000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,5,3,7,79],⟨[0,1],[]⟩⟩,[(23229,.height 7),(20175,.vote 4 5),(10260,.vote 5 6),(1642,.successor 1),(11995,.both 4 5),(22347,.both 5 6),(10352,.successor 6)],0x100000016cc7ff59100000014ab1b61710000001115c782010000001369abc8710000001253b6bba1000000133ab33b010000000fa55f5b9100000011f943a2010000000b5433ae210000000b253e02f100000009e3cb87b100000009b4d5dc810000000b834053310000000b833a011100000009980d8b21000000099807390100000005c19ec951000000045136a2e1000000123a658e110000000e63fd50b1000000099804cda100000007320205b100000009980fb0d100000007320b185100000004513de50100000002e0d3ee0100000008a25d1f6100000002e0c749c100000002e0ce8be1000000000000000,0x4000800,4⟩,
  ⟨⟨[0,0,1,1,5,3,7,87],⟨[0,1],[]⟩⟩,[(20388,.height 7),(17987,.vote 4 5),(11341,.vote 5 6),(4127,.successor 1),(6235,.successor 2),(9353,.gap 3 6),(5808,.both 4 5),(13726,.both 5 6),(11035,.successor 6)],0x10000001102010f01000000100c3c2e610000000c9af6ad010000000de55dfa010000000caf187e810000000b48580cc100000008f25dcc8100000009a74396c10000000b098e46810000000a585a985100000006db21f481000000066504b94100000009c163f59100000008b5e452b1000000059314ef9100000004878a53f100000006f7ef13e10000000322c437c10000000eddd8234100000009c19a23e10000000968633821000000053a02cdf100000008982ab7010000000487899f010000000539f5170100000002172ed601000000053a02cdf1000000021739cec100000002172ed601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,7,95],⟨[0,1],[]⟩⟩,[(19166,.height 7),(29751,.vote 4 5),(21527,.vote 5 6),(4107,.successor 2),(3825,.both 4 5),(14778,.both 5 6),(6846,.successor 6)],0x100000014ce76e5c10000001346be0ab10000000f1e7c03810000001085c1f7b1000000113acf882100000011e642ff210000000dbe00f7f10000000f2546ec210000000bb0b6f7e10000000b03ddb9f10000000a503bec5100000009a362ae61000000088c4545c10000000730aaa7d1000000071d1cb16100000005bc9d57510000000581ecd9d1000000042171ce410000000eea8775210000000beed33c51000000092de18ad100000006e269be5100000006a79b1f81000000050c639fa100000004216f200100000002c0f4c00100000002c0f971e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,7,103],⟨[0,1],[]⟩⟩,[(22234,.height 7),(13745,.vote 4 5),(15374,.vote 5 6),(10723,.both 1 2),(4967,.successor 2),(11511,.gap 3 6),(10723,.both 4 5),(4967,.successor 5),(5755,.successor 6)],0x1000000102b1c5761000000102b171341000000109f6b68b10000000f55f800410000000d988e71f10000000b05cd47810000000bc1233c110000000a77b726a10000000cdd5426f10000000aef4ac89100000007b8019451000000066ea424e10000000d2ad56ba10000000cc36d501100000008057f08c10000000777629c51000000089396500100000003dc0692010000000e26b6f1c100000009016112a1000000089398b6b100000003dc08a0e10000000b9416cc51000000066ebe4b11000000066ebbb8810000000292b8d001000000066eabfb910000000292ac38e10000000292aa2a01000000000000000,0x4440000000,4⟩,
  ⟨⟨[0,0,1,1,5,3,7,111],⟨[0,1],[]⟩⟩,[(21851,.height 7),(6616,.vote 3 4),(30471,.vote 4 5),(1269,.successor 0),(7590,.both 1 2),(14468,.both 4 5),(12486,.both 5 6),(5249,.successor 6)],0x100000012e6dba081000000112a91b781000000138385200100000011c72cf0a100000011768a58e10000000e595555c10000000fcd1272810000000e10ba72010000000aa3822c5100000008eaff2b0100000008dbacd441000000071f5531810000000f2d9696010000000f605922210000000c03df00c10000000bbb3da921000000071f6553310000000553b81fc100000010949dc0c10000000cbf8c4d01000000076be296510000000590e922410000000cbff997c100000008fa5c17210000000590f60a0100000003b5f95c010000000378b6b681000000000000000,0x11081000000000,4⟩,
  ⟨⟨[0,0,1,1,5,3,7,119],⟨[0,1],[]⟩⟩,[(24468,.height 7),(44811,.vote 4 5),(18488,.vote 5 6),(12234,.gap 3 6)],0x1000000148243620100000011c63a660100000011173827010000000fb933a9010000000dac2cec010000000c4e286e010000000c4e286e010000000af023f0010000000f0a316a010000000cfd2aad0100000009921f720100000008341af4010000000e5b2f2b010000000cfd2aad0100000008e31d3301000000078518b5010000000af023f001000000057811f80100000013d34123010000000dac2cec010000000e20d9160100000008341af4010000000e20d9160100000008341af4010000000a4121b101000000057811f80100000002bc08fc01000000000000000,0x2040000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,7,127],⟨[0,1],[]⟩⟩,[(20824,.height 7),(9074,.vote 3 4),(48782,.vote 4 5),(21320,.vote 5 6)],0x1000000184967460100000015f59fbe0100000016776db9010000001423a6310100000014f203c801000000129e3c4001000000129e3c4001000000104a74b801000000104a74b8010000000df6ad30010000000df6ad30010000000ba2e5a8010000000f1abca4c10000000d284f99010000000ba2e5a801000000094f1e2001000000094f1e200100000006fb5698010000000f7c1721010000000ba2e5a801000000094f1e200100000006fb5698010000000ad488110100000006fb56980100000006fb56980100000004a78f1001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,5,3,9],⟨[0,1],[]⟩⟩,[(642,.height 4),(4565,.height 6),(17658,.vote 1 2),(25505,.vote 2 3),(17515,.vote 3 4),(20676,.vote 4 5),(12770,.vote 5 6),(41,.both 1 2),(30,.nested 2 3),(598,.both 5 6)],0x100000006066e913100000005743093e100000004ce9a75e1000000044978e68100000004e523e12100000003b630052100000003a3dac541000000031eba18c100000002dd0ca461000000025a0a80a10000000274dfc8e100000001efbfff4100000002b5dace8100000001afdebce100000001414aaf01000000012efac9c1000000015407fee100000000e58231c100000000dc5a01410000000092e857010000000080931721000000006e33838100000000371a4c810000000024bb9bc100000000371351a10000000024bc4c01000000000000000,0xd3200e99864040000ed3906400001da7203b5986410d300003a600002,9⟩,
  ⟨⟨[0,0,1,1,5,3,11,2],⟨[0,1],[]⟩⟩,[(7357,.height 7),(20253,.vote 1 2),(5975,.vote 2 3),(6641,.vote 3 4),(23457,.vote 4 5),(11448,.vote 5 6),(13290,.vote 6 7),(128,.nested 2 3),(212,.successor 3),(2169,.both 4 5),(4041,.both 5 6),(5028,.nested 6 7)],0x1000000097eabfc71000000089c434e1100000006c94664d1000000073ab088d100000007e11921a1000000063f1a4ba10000000516601831000000053491ad01000000040a87b5f100000003a4b80091000000037469bb91000000031f9162810000000534759b8100000003a4b79f81000000034bffe261000000029a4ab5910000000215024b51000000018fccd4a1000000034be6db81000000029a35c561000000014d202e9100000001bc330dc1000000014d1fef41000000008544360100000006a1b4d3710000000601ee401100000004af2e10e100000003e76758a1000000031f80d50100000001d2494391000000018fc4c081000000031f66e1e10000000214ed1be100000001bc3359b1000000014d202e9100000000c7d7c45100000000854468a10000000214f7ea71000000018fb39b2100000000853bef4100000000c7e2145100000000853bbca1000000000000000,0x3d0c03a6c130130008000800000000000000018000000000001c000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,11,3],⟨[0,1],[]⟩⟩,[(7106,.height 7),(27679,.vote 1 2),(2211,.vote 3 4),(26058,.vote 4 5),(12470,.vote 5 6),(13293,.vote 6 7),(123,.nested 2 3),(205,.successor 3),(2095,.both 4 5),(3903,.both 5 6),(4857,.nested 6 7)],0x100000007c8e24d510000000733ad6cb10000000606f807a1000000064593d051000000079c215ea10000000608744e2100000004e9e1ea91000000050710098100000003e758ef910000000384fd06b10000000356317231000000030440b08100000003f0208bb1000000036e693a91000000032f0fc4e1000000028385e0510000000202dbdc710000000182216be1000000032efc8ec100000002836bf9d10000000141b625f100000001acf202810000000141b884f10000000080b0560100000004b03bbeb100000004027a4d5100000003c55acb2100000003044eb18100000001c293d9b100000001822fae8100000002432abee100000001ec58389100000001ad0aa1510000000141cd095100000000c12305710000000080c0bfe10000000202b82b9100000001820c71e10000000080ae2ec100000000c104b6b10000000080b01461000000000000000,0x18000003cc1e0062c4d200c808000e000000000000000000f0010c04000000000000f820388703018010000000100000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,5,3,11,5],⟨[0,1],[]⟩⟩,[(2263,.height 4),(2263,.height 5),(4465,.height 7),(28730,.vote 1 2),(5543,.vote 3 4),(30843,.vote 4 5),(13619,.vote 5 6),(10011,.vote 6 7),(80,.successor 3),(2183,.both 6 7)],0x100000008c580ec6100000007c68ecf6100000007c98e82f1000000070da6b1410000000834e2f4a10000000636febaa100000005ed11ac4100000005380c9da10000000475bfff3100000003ae618a8100000003e5ff18e10000000327cbb0e1000000041659ea3100000003a6ae09f100000003483c1f4100000002a126fe21000000021fa4a1210000000199082e210000000352790381000000029448e83100000001508f5f3100000001ce00c58100000001508f5f31000000008bc2156100000004fca08a11000000048d7c86210000000378284c1100000003090448210000000246b7a9b100000001c53a3fb100000001fcd7ce1100000001848570c10000000205f8f4b10000000143c1c8b100000000c23f6bb100000000818403610000000184783e0100000000817d6a0100000000817d6a01000000000000000,0x3cc3e00d13122912120c020000f001880000000000001f000e31870c4c06100c0020000000f90e0f1938718980c30038000000600000f002000000000001e0040000000002,9⟩,
  ⟨⟨[0,0,1,1,5,3,11,7],⟨[0,1],[]⟩⟩,[(1436,.height 4),(1436,.height 5),(4034,.height 7),(27417,.vote 1 2),(4982,.vote 3 4),(29288,.vote 4 5),(15842,.vote 5 6),(14128,.vote 6 7),(51,.successor 3),(1385,.both 6 7)],0x10000000734aaa1a100000006708b1ca10000000678d44a8100000005edcf143100000006aef423610000000526b5196100000004ec25ff81000000046295946100000003e189163100000003467da9810000000363e6f58100000002ceb03121000000037749f341000000030e10dd8100000002d95374910000000256e965510000000204c076e1000000018cf5f5e10000000293edddf100000001f8e27141000000012b768d41000000019d6c65f1000000012b768d41000000009d66e2a100000002e37b81e100000001ecfa09e1000000011f95905100000000f67b89410000000148ab245100000000cd682ec1000000007b3f405100000000522830a100000000f681780100000000522b280100000000522b2801000000000000000,0x1c01e61e0700c0689a842949420400000f001880000000000000000000807c080718c3862301840060000080000040000017803e43c020f351c9c691a061800f00100000c0000001e00180000000000000001e001ca0000000000000000002,9⟩,
  ⟨⟨[0,0,1,1,5,3,11,9],⟨[0,1],[]⟩⟩,[(3352,.height 4),(8349,.height 7),(33959,.vote 1 2),(29249,.vote 2 3),(12780,.vote 4 5),(4192,.vote 6 7),(3123,.both 5 6),(4996,.nested 6 7)],0x100000009a46d2971000000085c39aee10000000800271f0100000006fb9901110000000923929881000000075e4f4621000000073fa7686100000005fea2247100000005629dc101000000045c38049100000004c4a15bd100000003bf29eab1000000058af7e971000000045c2c244100000004bede73e100000003bf20051100000002aab67771000000023f7f40e100000004beee49a100000003bf29eab100000001df9e1d11000000027f6dd90100000001df94378100000000bfdc3601000000064424091100000004bece37f100000004a0265a3100000003bf0f314100000002850cb9d100000001df8363b1000000027f4dc75100000001df797e1100000000bfc6d4e100000002ff4a0b31000000023f7885c100000000bfd57ae1000000011fb4580100000000bfcd9001000000000000000,0x608086831008040800803198a1c0000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,5,3,11,11],⟨[0,1],[]⟩⟩,[(7872,.height 7),(29870,.vote 1 2),(31442,.vote 2 3),(3556,.vote 3 4),(9753,.vote 4 5),(5243,.vote 6 7),(140,.nested 2 3),(2376,.both 4 5),(4427,.both 5 6),(5322,.nested 6 7)],0x100000007f9195ef100000007272fba610000000638a115810000000588fd6b11000000068cbcb281000000059b28e3a10000000505b0b0d1000000048f91133100000003bafa66e10000000324670e910000000339420bd100000002d9b275b100000004d930c7c1000000038a1b87c1000000039c47005100000002d9ab6b5100000001e0f6987100000001b5c980e1000000039c6069a100000002d9c09871000000016cda799100000001e6770501000000016cd36f410000000091e98401000000039c73d8f100000002d9d0ca81000000016ceaabb100000001e68a7451000000016ce3a1510000000091f678e10000000247debdb100000001b5e3c2c10000000091f876e100000000daf194810000000091f2d501000000000000000,0x10c004341a1041002206000040018a283900000000020002,8⟩,
  ⟨⟨[0,0,1,1,5,3,11,13],⟨[0,1],[]⟩⟩,[(56,.height 4),(380,.height 5),(56,.height 6),(6935,.height 7),(25704,.vote 1 2),(40918,.vote 2 3),(5660,.vote 4 5),(2514,.vote 5 6),(17777,.vote 6 7)],0x100000007a72bda0100000006d2aee10100000005fe31e8010000000529b4ef0100000005fc97c00100000005281ac7010000000529b4ef01000000045537f60100000005dba240010000000508bf6f010000000508bf6f010000000435dc9e01000000058350630100000003f014d90100000003ee7ab101000000032677140100000003e4ddc101000000031cda240100000002a759930100000001d476c20100000001b84fba01000000025b3f270100000001933b8a01000000018cd2ea010000000044c76c0100000000384e10010000000028a06401000000001c270801000000000802c8010000000003345001000000002eb120010000000015be68010000000003345001000000000000000,0x81000200044020002000004001000000200008080000000000,13⟩,
  ⟨⟨[0,0,1,1,5,3,11,15],⟨[0,1],[]⟩⟩,[(1492,.height 4),(2780,.height 6),(3938,.height 7),(27701,.vote 1 2),(43562,.vote 2 3),(1964,.vote 3 4),(5641,.vote 4 5),(11531,.vote 6 7),(1390,.both 5 6)],0x100000007e9cb64c10000000701d3d621000000060cb506510000000526339b6100000005e666800100000005015b38c10000000500c82e91000000042bea2201000000047bfbc00100000003b9ca46a100000003c32620210000000308ca94e10000000556ea686100000003d0ac106100000003abd3adc10000000308c78f7100000002ad90236100000002180cfac1000000031fe26f410000000259d6fbe10000000184654a71000000021fbcc701000000018462450100000000e1558c0100000001aae6685100000000d574b6e100000000d571b171000000005561e2c10000000100233d81000000005561e2c100000000555f7801000000000000000,0x20c00010a03801c218c34c000000188000004000c2c507601831000020000000800002,8⟩,
  ⟨⟨[0,0,1,1,5,3,11,21],⟨[0,1],[]⟩⟩,[(1774,.height 5),(1774,.height 6),(1774,.height 7),(18998,.vote 1 2),(23480,.vote 2 3),(15446,.vote 3 4),(21024,.vote 4 5),(9245,.vote 5 6),(6485,.vote 6 7)],0x1000000068ae66a0100000005f2a2ec01000000055a5f6e0100000004c21bf001000000055a5f6e010000000429d872010000000429d87201000000039194f401000000035ed3ca0100000002c6904c0100000002f951760100000002610df8010000000293cf220100000001c8ca7a01000000019609500100000001634826010000000196095001000000013086fc0100000001fb8ba401000000019609500100000000fdc5d20100000000cb04a8010000000098437e01000000006582540100000001c8ca7a0100000001634826010000000196095001000000013086fc010000000098437e0100000000658254010000000065825401000000000000000,0x80002004000080410000000100880100000000010020c40400030244400000000000000000000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,5,3,11,23],⟨[0,1],[]⟩⟩,[(1564,.height 5),(1564,.height 6),(1564,.height 7),(18585,.vote 1 2),(24614,.vote 2 3),(16047,.vote 3 4),(20440,.vote 4 5),(9681,.vote 5 6),(5939,.vote 6 7)],0x100000005c4a19401000000053e64580100000004b8271c010000000431e9e00100000004b8271c0100000003abaca40100000003abaca40100000003256f680100000002f8b054010000000272731801000000029f322c010000000218f4f0010000000245b404010000000192b7b4010000000165f8a0010000000139398c010000000165f8a001000000010c7a780100000001bf76c8010000000165f8a00100000000dfbb640100000000b2fc500100000000863d3c0100000000597e28010000000139398c01000000010c7a780100000000863d3c0100000000597e280100000000597e2801000000000000000,0x20004890400000040100000040001000200080000000000001800060080c000408310800000000000000000100000000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,11,29],⟨[0,1],[]⟩⟩,[(2805,.height 6),(1566,.height 7),(17500,.vote 1 2),(24637,.vote 2 3),(15705,.vote 3 4),(21113,.vote 4 5),(9805,.vote 5 6),(5467,.vote 6 7),(1402,.both 5 6)],0x1000000058f51b5a100000005153649c1000000047aacbd810000000415347d81000000049242a68100000003982654810000000380906b81000000031532b14100000002d5803a41000000025b64ce610000000286741981000000020f4b6ac1000000023213f221000000018830bc210000000162ff9841000000013631de41000000015b630221000000010964244100000001b592aac1000000015db5a5a100000000dba88cd100000000b336e8010000000086692e0100000000599b7401000000014cd403810000000102790ec100000000562d3c4100000000561e9641000000000000000,0x2a1244a0100000012c0100000001000000100090001800000000000010001804030004041904200000000000000100000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,11,31],⟨[0,1],[]⟩⟩,[(2518,.height 6),(1644,.height 7),(17433,.vote 1 2),(24277,.vote 2 3),(15644,.vote 3 4),(20892,.vote 4 5),(10154,.vote 5 6),(6179,.vote 6 7),(1259,.both 5 6)],0x1000000055647e13100000004e1da3d2100000004504d43c100000003ee67ed4100000004657b5341000000037754874100000003622677c100000002faf59d6100000002c1c25ce1000000024d54b8d10000000273ffabc1000000020237c9a1000000022f07d6f10000000188eb6cf100000001678bfde1000000013882f9e10000000159e268f1000000010979f5e100000001a425c1a1000000014e71cab100000000d641e95100000000bc241001000000008d1b0c01000000005e12080100000000e801b1a1000000004d55e5e1000000004d55e5e1000000000000000,0x2001509225008000000430040000000100000000400240003000000000000008000c020180005020c820c000200000000000401000000000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,11,35],⟨[0,1],[]⟩⟩,[(2926,.height 6),(12992,.height 7),(31843,.vote 1 2),(39246,.vote 4 5),(231,.successor 2),(6275,.both 4 5),(2907,.successor 5),(3580,.slope 6 7)],0x10000000c76a4a8310000000b163329a100000008da93ed5100000008e7c90fa10000000c5586531100000009efb1bae10000000820708f5100000007ff5274c1000000053e91d871000000048b0bede100000004846e7a7100000003d0e88fe100000007efa62c4100000005ff44cb1100000006ff5d33f10000000545216d110000000316c96801000000025ca60a01000000068b145fa10000000516cda3a1000000022e573de100000004d8ce1e4100000003a2901b110000000174381601000000064d28e71100000004d8da7a5100000004d8e4174100000003a2a26a91000000022e6a1a01000000017446bc01000000022e64557100000001743b32e1000000000000000,0xf01cb27291989040c00000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,5,3,11,39],⟨[0,1],[]⟩⟩,[(2976,.height 6),(12772,.height 7),(32388,.vote 1 2),(39535,.vote 4 5),(6033,.both 4 5),(2795,.successor 5),(3500,.slope 6 7)],0x10000000c5f27f3110000000af94116e100000008e6ba137100000008e6bc19e10000000c0eba7ab100000009c6dfbea1000000082d726f7100000007f6575d9100000005483efdd1000000048ef324a1000000048ef759d100000003d5ab80a100000008140231310000000601805201000000075aba8d31000000054838ae01000000031c564e0100000002630eaa01000000066a6a26e100000005112ccde1000000022bf320a100000004f7ba8931000000039e804e0100000001729dee0100000004d33c4971000000039e6dfe81000000022bd6ec0100000001728f480100000001729583a1000000000000000,0x780cb27291989086000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,11,43],⟨[0,1],[]⟩⟩,[(2894,.height 6),(13003,.height 7),(31806,.vote 1 2),(39383,.vote 4 5),(358,.nested 2 3),(6090,.both 4 5),(2821,.successor 5),(3644,.slope 6 7)],0x10000000d070c55310000000ba04ecbd1000000095527e6c100000009796af6d10000000c6bc3916100000009fc4940c1000000083170aa6100000008098203f100000005c264f881000000052b9fee51000000048a31982100000003cf210841000000092187d321000000072022d8610000000704de66a100000005453b1b5100000003baaa880100000002590b30010000000693636fc1000000051d4f46c1000000023123964100000004def9fa0100000003a73da95100000001761b7c0100000004def9fa0100000003a73da95100000001761b7c0100000002311f1521000000017615d841000000000000000,0x1e065972a6c488c00000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,11,47],⟨[0,1],[]⟩⟩,[(2738,.height 6),(12974,.height 7),(31847,.vote 1 2),(39908,.vote 4 5),(6020,.both 4 5),(2789,.successor 5),(3724,.slope 6 7)],0x10000000cefa69ae10000000b8a947921000000095a60b1810000000979431a210000000c078e61c100000009c1135181000000080774d9c100000007f199fd6100000005be02f3010000000523fd5f21000000046b171b4100000003b240c5810000000935e9d34100000007110478c100000007355649610000000524085ba100000003b239e30100000002407f02010000000666880381000000050e17be81000000022a94378100000004f4c8a161000000039c5bcda10000000171b38e01000000039c6e1d210000000171c234010000000171c91681000000000000000,0x1e0659754d9223000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,11,55],⟨[0,1],[]⟩⟩,[(2216,.height 6),(10175,.height 7),(37378,.vote 1 2),(46251,.vote 4 5),(3979,.slope 6 7)],0x1000000098c160901000000082993a401000000082993a40100000006c7113f01000000084f24570100000006ec9a9f010000000762c3a50100000005e2b6fe8100000005648eda0100000004020c750100000004b35151010000000350ceec0100000005648eda0100000004020c750100000004b35151010000000350ceec01000000029f8a100100000001ee4c870100000004279d28010000000376584c010000000213ce940100000002c51370010000000213ce9401000000016289b8010000000213b89b0100000001627b1201000000000000000,0x1e02a1000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,11,63],⟨[0,1],[]⟩⟩,[(1981,.height 6),(10907,.height 7),(35787,.vote 1 2),(46861,.vote 4 5),(4463,.slope 6 7)],0x10000000a1519b80100000008a45f30010000000907644f010000000796a9c70100000008a45f30010000000733a4a8010000000796a9c701000000061f18c2010000000625ef3f0100000004b534b70100000004b534b70100000003447a2f010000000625ef3f0100000004b534b70100000004b534b70100000003447a2f0100000003447a2f0100000001d3bfa70100000004522f98010000000399d25401000000022917cc0100000002e1751001000000022917cc010000000170ba88010000000170ba8801000000000000000,0x3c05420000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,11,75],⟨[0,1],[]⟩⟩,[(18034,.height 7),(13001,.vote 1 2),(20924,.vote 4 5),(18804,.vote 5 6),(418,.nested 2 3),(3280,.successor 3),(7115,.both 4 5),(13257,.both 5 6),(5167,.successor 6)],0x100000010912fb9c10000000f18e671810000000cf8afa4810000000c89491e31000000100a7f28210000000e3e3de86100000009f98f8a110000000baea50dc100000008c9716891000000076a0135d1000000068f680e31000000068f6616c1000000091ef9f8410000000769ecdb31000000084446d51100000006785348e100000003ffc55f5100000003253331a10000000c90fc804100000009ff71f41100000005baba56210000000724d25cf100000005baa0e4d100000002e041720100000006d45c8931000000051f4ceae100000001b5206c81000000028f8b79f100000001b50c11e1000000000000000,0x14c0092004000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,5,3,11,79],⟨[0,1],[]⟩⟩,[(16213,.height 7),(11354,.vote 1 2),(20759,.vote 4 5),(14788,.vote 5 6),(3129,.both 1 2),(4762,.successor 3),(7143,.both 4 5),(13307,.both 5 6),(8545,.successor 6)],0x10000000e89f18d710000000dcd6eb0610000000d5f3f94310000000bff3bbbd10000000e2e53e3510000000cf1e37801000000096cfe30110000000b23b75d8100000008fbec0c3100000006dafc793100000005ff84841100000005ff85cf0100000007cde1cc4100000006db0a2d51000000069f63b0d100000005b67e4e41000000036d8195f10000000292189fe10000000a5fe65de10000000891b369510000000448d99c11000000053bc25c210000000448eabd3100000001b6c43801000000052431b5e100000001b6b6ab4100000001b6c45f61000000000000000,0x298091481000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,11,95],⟨[0,1],[]⟩⟩,[(16727,.height 7),(1817,.vote 1 2),(35327,.vote 4 5),(26630,.vote 5 6),(3489,.successor 3),(9749,.both 5 6),(6261,.successor 6)],0x100000011c67a8a5100000010603cb6610000000f32063c410000000e095a20510000000ddadf8e410000000f34b267c10000000bc42d3b410000000cddd31aa10000000b89772e21000000095b94f43100000008ceb1374100000008301480610000000704b5e77100000005d942d7c100000005d9387c3100000004adc7312100000004adcfc811000000038255e6210000000bb2450661000000095b69c35100000005d92427a100000004adbd180100000003824dd2010000000256de8c010000000256d7fa21000000000000000,0x10492008000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,11,107],⟨[0,1],[]⟩⟩,[(19386,.height 7),(29892,.vote 1 2),(27524,.vote 4 5),(3975,.successor 1),(653,.nested 2 3),(327,.successor 3),(11109,.both 4 5),(7134,.successor 5)],0x10000000fa304d8210000000edb994af10000000d8e8d03710000000c3133b07100000012ef7f68e10000000d9ac683610000000c458a4db10000000af0683be10000000839c1a35100000006dc60d23100000006f0cd9391000000059ba403a10000000d5d4c22910000000ab2ea47210000000b9c80d57100000008ef07fd31000000055e1ee7010000000408e2f2010000000e6f74e1e10000000b4a01d06100000004ff14042100000008fe9db78100000006c14f752100000002bd10a80100000003ff8f559100000002aa621c21000000000000000,0x8184000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,11,111],⟨[0,1],[]⟩⟩,[(20015,.height 7),(24123,.vote 1 2),(29814,.vote 4 5),(479,.successor 0),(6512,.both 1 2),(13024,.both 4 5),(6033,.successor 5)],0x1000000105a748a010000000f84b48a010000000fa027ec010000000e101b4e0100000012c02382010000000e10189c010000000e102364010000000c8016c60100000009601b300100000007d013f60100000007d016a80100000006400f6e010000000e103642010000000c802f08010000000be026c0010000000a6acaac0100000006401ce80100000004b015ae010000000c801414010000000af0123e0100000004b00ae60100000009601de20100000007d016a80100000003200e7401000000032003ac01000000000000000,0x484100000000,4⟩,
  ⟨⟨[0,0,1,1,5,3,11,127],⟨[0,1],[]⟩⟩,[(20344,.height 7),(17387,.vote 1 2),(62269,.vote 4 5)],0x100000014766b280100000012305f400100000012305f40010000000fea53580100000014766b28010000000fea5358010000000fea5358010000000da44770010000000da44770010000000b5e3b88010000000b5e3b880100000009182fa0010000000da44770010000000b5e3b88010000000b5e3b880100000009182fa00100000009182fa00100000006d223b8010000000da44770010000000b5e3b880100000006d223b80100000009182fa00100000006d223b801000000048c17d001000000000000000,0x410000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,5,3,13,2],⟨[0,1],[]⟩⟩,[(2121,.height 4),(2121,.height 5),(4488,.height 7),(29358,.vote 1 2),(3979,.vote 3 4),(26955,.vote 4 5),(11473,.vote 5 6),(17385,.vote 6 7),(75,.successor 3),(2045,.both 6 7)],0x100000008822615d100000007863a164100000007644980e100000006b63fb69100000008107e88e10000000621404ee100000005dbf7dec10000000529a131e1000000046af028f100000003b001f78100000003e41fdfa100000003292f6da1000000045d2e5631000000039bcbb0a1000000035d46dcb100000002a2566ab10000000228f20a6100000001a21aff61000000032827c4c100000002809ae36100000001cf7865d10000000151318c610000000151318c61000000009463e7210000000552009ea100000004a04692a1000000041a7e268100000003857ebed100000002d811956100000001a8a44e91000000016c03b841000000025878ed3100000001e5619f9100000001a01b2751000000012f5ca8e100000000b5f848910000000079533121000000016c18020100000000795d560100000000795d5601000000000000000,0x4000e00c513010048000f00000001800000007c80f38cf01380700e0003800000000003e4079c678e27019c00f0001c000003e10800000000000007c3180000000000002,10⟩,
  ⟨⟨[0,0,1,1,5,3,13,3],⟨[0,1],[]⟩⟩,[(2165,.height 4),(2165,.height 5),(4611,.height 7),(29470,.vote 1 2),(3754,.vote 3 4),(27212,.vote 4 5),(11514,.vote 5 6),(16943,.vote 6 7),(77,.successor 3),(2089,.both 6 7)],0x100000008a71509f100000007addfbc410000000786cddbc100000006d452a1b1000000084492a26100000006495ee2610000000602a4cec1000000054bc50261000000048939db3100000003c98d8e8100000003fea7ea21000000033efef9210000000477b5a9a100000003b395ee81000000037424c7d100000002b47bd6d10000000238a2abe100000001ae1acde1000000033be552c1000000028feda14100000001dbed00f1000000015a38f641000000015a38f64100000000991880a100000004b06539210000000423645ee10000000398709f9100000002e762ffe100000001b1b7cc510000000173b57741000000025fdfe77100000001ef9a155100000001a8db45f10000000135be954100000000b9e56a51000000007be9cca10000000173a59a01000000007be1de01000000007be1de01000000000000000,0x7018a26020090000e0000000400000007c01e27809c03807000180000001f203ce33c71380ce0078000e000007c22000000000003e118000000002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,5,3,13,5],⟨[0,1],[]⟩⟩,[(13370,.height 7),(31170,.vote 1 2),(18268,.vote 4 5),(4536,.vote 5 6),(10632,.vote 6 7),(1278,.both 1 2),(272,.successor 3),(3970,.both 4 5),(7396,.both 5 6),(9109,.nested 6 7)],0x10000000ca208e5e10000000b6a7347210000000c0f86e2810000000a59809ae10000000d0e1846e10000000a15df19610000000a411a289100000009240a4a61000000083760a561000000068a18ce61000000072fa7c1610000000585d5f631000000067e7658a100000006085acea1000000053b1c913100000004c333311100000003cf5c8c8100000002db7f84010000000589de065100000004c33233f1000000035094a861000000026191d2b1000000026199099100000000f3d0fe01000000076266d6e10000000631230b4100000006e863dfa100000005b722f6c100000004681cad6100000003558c3cc100000003ee1f7ba100000002db91edc1000000032ce7d4a10000000261a8b611000000016dd2118100000000f3dd88010000000392dc83a100000002db8a5ec1000000018c75a7a100000000f3d6ddc100000000f3dca341000000000000000,0x420040000c00018108020004002,6⟩,
  ⟨⟨[0,0,1,1,5,3,13,7],⟨[0,1],[]⟩⟩,[(2222,.height 4),(2222,.height 5),(2222,.height 6),(3116,.height 7),(30189,.vote 1 2),(4835,.vote 3 4),(27675,.vote 4 5),(12291,.vote 5 6),(15227,.vote 6 7)],0x10000000980cb69010000000868ede7010000000863ed6281000000078ba24a81000000090ba79e0100000006dbec9a01000000069c5a300100000005c40f1801000000050557da01000000042d0cc201000000046c9f2c01000000039454140100000004defa13010000000406aefb0100000003d3e67e0100000002fb9b6601000000027c76920100000001e3bde4010000000383075e0100000002bba9c5010000000216866101000000017dcdb301000000017dcdb30100000000b24c8801000000046949e68100000002fadcf80100000001bd00e601000000017d6e7c0100000001fc935001000000013ddc120100000000beb73e01000000007f24d401000000017d6e7c01000000007f24d401000000007f24d401000000000000000,0x1808901000c0000000003c01c4e0260300300080003c01ccce32606600e0018000780000000000f02000000002,9⟩,
  ⟨⟨[0,0,1,1,5,3,13,9],⟨[0,1],[]⟩⟩,[(11594,.height 7),(30112,.vote 1 2),(22869,.vote 2 3),(10986,.vote 4 5),(5896,.vote 6 7),(686,.both 1 2),(3499,.both 4 5),(6520,.both 5 6),(7838,.nested 6 7)],0x100000009d570678100000008b3dea6510000000852146c71000000077ed1fc110000000b245a417100000008170b7af1000000076acb6b9100000006b7a4ebb100000005c6341b3100000004ae8db55100000005515ec6210000000432c0691100000005930377b100000004ae72e6d1000000052690a3210000000432aa125100000002d03282010000000284cd2401000000049e50eba10000000432d0078100000002cc8c5c2100000002196666110000000219500f5100000000d6eb8801000000075d3140410000000526ce01c1000000049e5e1aa10000000432dd368100000002cc9c2e21000000021973951100000002a1ce0b2100000002195d3e5100000000d6f6140100000002f06ecdd10000000284ee17a1000000014280573100000000d6fffce100000000d6ee1de1000000000000000,0x600088040410042045068200040002,7⟩,
  ⟨⟨[0,0,1,1,5,3,13,11],⟨[0,1],[]⟩⟩,[(2064,.height 4),(2064,.height 5),(2064,.height 6),(4256,.height 7),(30069,.vote 1 2),(40575,.vote 2 3),(8366,.vote 4 5),(10544,.vote 6 7)],0x1000000090ff2400100000007e506d00100000006d5cd38010000000620fc2801000000088a8218010000000634ab380100000005be90d8010000000509bfc801000000054876780100000004644480010000000458983801000000038815500100000005e195b00100000004644480010000000477f3900100000003881550010000000311faf001000000025d29e00100000003d1ef900100000002eb4c98010000000278dbb80100000001c40aa80100000001c40aa80100000000f387c00100000002ffab7001000000024e83e001000000012741f001000000019d5c5001000000012741f00100000000761a600100000001624f200100000000761a600100000000761a6001000000000000000,0x10c004503183040006003482000300062c43b040010100020080002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,5,3,13,13],⟨[0,1],[]⟩⟩,[(9545,.height 7),(28369,.vote 1 2),(26861,.vote 4 5),(11033,.vote 5 6),(10353,.vote 6 7),(512,.both 1 2),(2612,.both 4 5),(4866,.both 5 6),(5849,.nested 6 7)],0x10000000883ba992100000007921830010000000768002ac10000000691ebc1610000000a02f96a8100000007dc7f9481000000081a8a44010000000710648041000000051b655841000000044550eb210000000565ccbcc1000000045ba6f54100000004d1a60e610000000417ac3441000000041da5507100000003a1c0a811000000029928096100000002475b5ec100000003b230b7810000000361fa5501000000026357cc8100000001d0e3d5b100000001d0ea39a100000000d37ca0010000000462d9740100000003c27200410000000281988cc100000001e1311541000000019109181100000000a0621ec1000000023182086100000001e14ba40100000000f0a33fe100000000a06cd7c100000000a071f481000000000000000,0x4924348000000030490830000018092294430000002000002000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,13,15],⟨[0,1],[]⟩⟩,[(1670,.height 4),(1670,.height 5),(1670,.height 6),(4467,.height 7),(30396,.vote 1 2),(29087,.vote 4 5),(15243,.vote 5 6),(15799,.vote 6 7)],0x100000009099f990100000007fa7bfa0100000007cab4880100000006eb585b0100000009692e7d01000000074ae73f01000000071b1fcd01000000063bc3a00100000005ac6d4a0100000004cd111d0100000004fcd88f01000000041d7c6201000000052311b701000000043d56ae01000000044d43d401000000036de7a701000000030e58c301000000025ec4080100000003829e630100000002a5d90d810000000266888e8100000001b6f3d38100000001b6f3d38100000000ff9a9201000000023d595801000000011eacac0100000000eee53a01000000005f8ee401000000011eacac01000000005f8ee401000000005f8ee401000000000000000,0x20049090c20800000000000060458206000000000180c5894430000020000c000000000003000000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,13,21],⟨[0,1],[]⟩⟩,[(2041,.height 5),(2041,.height 6),(2978,.height 7),(24761,.vote 1 2),(5823,.vote 3 4),(33747,.vote 4 5),(17637,.vote 5 6),(10972,.vote 6 7)],0x100000007f61b5f01000000072c1e6301000000074f8272010000000685857601000000074f82720100000005bb887a0100000005bb887a0100000004f18b7e0100000004b726c30100000003ed29c70100000004278e8201000000035d918601000000033dfb960100000002ae63550100000002ae635501000000021ecb140100000002592fcf0100000001c9978e01000000025df6f401000000022392390100000001ce5eb3010000000166fca28100000000ff9a920100000000aa670c01000000020d8a93010000000198c11d0100000001d325d801000000015e5c620100000000af2e31010000000074c9760100000000af2e31010000000074c97601000000000000000,0x1802ac128520000040000000000000e002400040000000000007802644410800000000002000000000001800000000000002,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,5,3,13,23],⟨[0,1],[]⟩⟩,[(1549,.height 5),(1549,.height 6),(3249,.height 7),(24506,.vote 1 2),(5678,.vote 3 4),(32546,.vote 4 5),(18327,.vote 5 6),(12598,.vote 6 7)],0x10000000766069b0100000006b06fca0100000006c393b101000000060dfce00100000006c393b1010000000558660f010000000558660f0100000004a2cf3e0100000004767e070100000003c0e7360100000003ed386d010000000337a19c01000000033bf3910100000002b2adf70100000002b2adf7010000000229685d010000000255b9940100000001cc73fa01000000027db8d60100000001f4733c0100000001e0739b0100000001572e01010000000116dd290100000000b9e8c60100000001363881010000000109e74a010000000084f3a5010000000058a26e010000000058a26e01000000000000000,0x2fc0249864a02240000008000000800000005f0049c00040000000000000013d004cf020910000006000003c8000000000017900000000000000002,10⟩,
  ⟨⟨[0,0,1,1,5,3,13,29],⟨[0,1],[]⟩⟩,[(1315,.height 5),(1315,.height 6),(3597,.height 7),(22821,.vote 1 2),(6757,.vote 3 4),(32521,.vote 4 5),(19156,.vote 5 6),(12518,.vote 6 7)],0x1000000077822d60100000006c5faed0100000006c5faed010000000613d3040100000006c5faed010000000561ab1b010000000561ab1b0100000004af8332010000000489e3d90100000003d7bbf00100000003fd5b4901000000034b3360010000000366dde50100000002da55550100000002da555501000000024dccc50100000002736c1e0100000001e6e38e01000000021677bb0100000001f0d862010000000189ef2b01000000015f5568010000000134bba50100000000cdd26e01000000012cfac80100000000e1bc1601000000004b3eb2010000000070de0b01000000004b3eb201000000000000000,0x20249849091240000182000000000000000308140014004000000000061086820003400600100000c0000000000000d0000000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,13,31],⟨[0,1],[]⟩⟩,[(1881,.height 6),(3681,.height 7),(22359,.vote 1 2),(6786,.vote 3 4),(31723,.vote 4 5),(19386,.vote 5 6),(13244,.vote 6 7),(940,.both 5 6)],0x100000006e9e2bf41000000064cbb79010000000644d35a0100000005ad9a2b010000000648c76981000000050a84cd81000000050690be01000000046b637f810000000440ae7d8100000003a387374100000003c45a1281000000032538c481000000034edd88c100000002caa0fec100000002caa0fec100000002485e7c810000000261508bc100000001df0e0981000000024d897f2100000001cc4b53c100000001c857444100000001461c1501000000013bf1590100000000d2a0e60100000000ad5612810000000039cc3d810000000039bd9781000000000000000,0x60524e124244908000382200000002000000001d184b0005800c003000040000e8c50d8200036003800600000e80000000000001d000401000000000002,9⟩,
  ⟨⟨[0,0,1,1,5,3,13,35],⟨[0,1],[]⟩⟩,[(7127,.height 6),(10202,.height 7),(26989,.vote 1 2),(38802,.vote 4 5),(7165,.both 1 2),(6639,.both 4 5),(3075,.successor 5)],0x10000000c25dba9410000000b781162010000000e39b6c5c10000000ae285d7b10000000daa8f3441000000098eb7e4010000000bbcf3afd100000008c2ce50e1000000098430afb100000006e7194681000000079be35381000000054f4c62710000000848b0bbd100000008c2f429f1000000072b376101000000072b24a091000000054f5e0c0100000003fb86890100000007ec5916d10000000593372e21000000041bc68d510000000263a7fb6100000003fb85ebf10000000197cf6a01000000051908b6b1000000054f5d4f9100000003fb8f5be100000003fb85ebf10000000263b71f010000000197cf6a010000000197ceec61000000000000000,0x1dc1a985900000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,5,3,13,39],⟨[0,1],[]⟩⟩,[(7333,.height 6),(10498,.height 7),(27971,.vote 1 2),(33703,.vote 4 5),(10498,.both 1 2),(6831,.both 4 5),(3165,.successor 5)],0x10000000b5951a4f10000000b068305c10000000ff352c3010000000b33713bb10000000d84b303a10000000930192b210000000d341b3a010000000903f263e10000000ab6e64271000000071a56b28100000008ac587ba10000000576bb1271000000092fe9c6010000000903cae4f1000000078c5111a100000007603230910000000576a8a4010000000418fe7b01000000091739880100000005bcb8382100000004fa4ec97100000002757549610000000418ffeaf100000001a398fe010000000576aa5d910000000418ffeaf10000000275657d0100000001a398fe0100000001a39a2461000000000000000,0x18920000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,13,43],⟨[0,1],[]⟩⟩,[(7163,.height 6),(10254,.height 7),(32327,.vote 1 2),(33290,.vote 4 5),(7202,.both 1 2),(6673,.both 4 5),(3091,.successor 5)],0x10000000c35a5e4d10000000b87017d410000000e4c4bef610000000af0ba40510000000dbc5b4dd1000000099b2b41510000000bcc4a95c100000008ce3e1e1100000009a28f3511000000070b62c5e100000007a5cd1d21000000055632b99100000008ce5afd51000000096808a291000000073479b0b1000000073474a371000000059a8ba7010000000400ace50100000007f6ba4521000000059a82cfe10000000421270d110000000266c64ea10000000400b56b010000000199dec2010000000400b717710000000400b56b010000000199dec2010000000199e593a1000000000000000,0xc54800000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,13,47],⟨[0,1],[]⟩⟩,[(7290,.height 6),(10436,.height 7),(28021,.vote 1 2),(33880,.vote 4 5),(10436,.both 1 2),(6791,.both 4 5),(3146,.successor 5)],0x10000000b4824d4510000000af5cf14410000000fdb31c9b10000000b22790b310000000d703efd2100000009222cbc210000000d2020a4e100000008f648b5a10000000ac22b8b01000000072b6a1f21000000089f3adaa1000000056e7765f1000000095840a4210000000992b1d1610000000781040be1000000075521091100000005b3fae2010000000412d7c6010000000909723e1100000005b400f82100000004f2c0cc310000000271b6b1610000000412da4f3100000001a1231c010000000412da4f3100000001a1231c0100000001a1252361000000000000000,0x31520000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,13,55],⟨[0,1],[]⟩⟩,[(7684,.height 6),(7684,.height 7),(33529,.vote 1 2),(43419,.vote 4 5),(7684,.both 1 2)],0x100000009b4d743c100000008e9287f010000000da4a691c10000000928f880010000000b1cf66181000000076cf714810000000b52542e21000000074ca606010000000b4a3fea81000000077149e8010000000928afce5100000005b99b5001000000074db60a41000000077149e80100000005d9ec5e8100000005b99b500100000005b99b5001000000044b347c0100000007750b5821000000044b347c0100000005475cd681000000029385e401000000029385e40100000001b7ae9801000000029385e40100000001b7ae9801000000000000000,0x1820000000000000000020000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,13,63],⟨[0,1],[]⟩⟩,[(6836,.height 6),(8709,.height 7),(33195,.vote 1 2),(42551,.vote 4 5),(7772,.both 1 2),(937,.slope 6 7)],0x100000009d1755a4100000009036a1a010000000dccc133410000000943ee5b010000000b3db38b010000000782d5fa010000000b7397d46100000007621ed9810000000b6098a591000000076f42dd010000000922211df1000000059dcc2c01000000073af3a041000000076f42dd0100000005be834c81000000059dcc2c0100000005d19773010000000414d87801000000078ae84ae10000000457cb24010000000556d6c581000000029b137c01000000029b137c0100000001bcb7a80100000001bcc64e01000000000000000,0x40000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,13,77],⟨[0,1],[]⟩⟩,[(19192,.height 7),(11684,.vote 1 2),(23665,.vote 4 5),(13946,.vote 5 6),(1489,.both 1 2),(3107,.successor 3),(7594,.both 4 5),(14148,.both 5 6),(5175,.successor 6)],0x100000011266693b10000000fb5a839e10000000f3b586a210000000d68dd8e01000000110de743210000000d68fcd9e10000000e524b4aa10000000c7fca004100000009c3fc144100000007f187250100000008dae21841000000070866bac10000000955184d0100000007f188ee8100000006f29338e100000006f29baca1000000044ca9204100000003637bd9810000000ba91c0d410000000abfd1efb100000007b04382a10000000631a730f10000000631a96cd100000003220f26010000000660acc0e100000005776599c100000002bbb7d50100000001d2769ac100000001d2786441000000000000000,0x12008400000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,13,79],⟨[0,1],[]⟩⟩,[(18396,.height 7),(14337,.vote 1 2),(22655,.vote 4 5),(12706,.vote 5 6),(3775,.successor 3),(7550,.both 4 5),(14066,.both 5 6),(6516,.successor 6)],0x100000011271f8a010000000fb244ae010000000e34510c610000000d1a5f4661000000105ef89f810000000d1a59d1810000000d4c67b5210000000c32770681000000091fedc1a100000007ab12e5a1000000083806992100000006c32cd481000000095b19550100000007ab1514610000000699e6a2410000000699e4fe41000000040b8b01a10000000323a71f410000000c9b20ae210000000a1cd4aaf1000000077647f68100000005956c2d8100000005956ee7f100000002a7c77001000000056f4918c100000001cfc24e0100000001cfc47cc1000000000000000,0x4802100000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,13,93],⟨[0,1],[]⟩⟩,[(268,.height 4),(17522,.height 7),(34172,.vote 1 2),(26723,.vote 4 5),(12017,.vote 5 6),(579,.both 1 2),(268,.successor 2),(8450,.both 5 6)],0x10000001106da32910000000f35188aa10000000f3527dac10000000d2e0b30210000001286c70ae10000000e789ec9210000000e9c37e0810000000c835652410000000b26fe6421000000091fe37ce10000000a6a84a2a10000000851a4d7c10000000783af3021000000066e599381000000069adb515100000005a91964110000000511bbc9a1000000041ff35d410000000c047b85d10000000b00e35a2100000008fc4cb761000000076e15bf1100000005ef42aa0100000003ea9dec01000000030a9aaa8100000002070d1341000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,5,3,13,95],⟨[0,1],[]⟩⟩,[(17226,.height 7),(2290,.vote 1 2),(43257,.vote 4 5),(29000,.vote 5 6),(8227,.wait 5 6 5)],0x100000010d6950f810000000effd21d210000000ea781eea10000000cfce713810000001042134ae10000000dfe5b78210000000da60b49a10000000bfb706e810000000acdd3f2a100000008f711004100000009cc5d4da100000007f59a5b4100000007524ec1010000000641270501000000066861be810000000566eb198100000004f13aed0100000003efc448010000000d84e436b10000000acdcaf1210000000a15dfc1f10000000753bc769100000005c684fa0100000003d9adfc010000000202e8c941000000000000000,0x9240000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,13,111],⟨[0,1],[]⟩⟩,[(21513,.height 7),(26533,.vote 1 2),(23955,.vote 4 5),(514,.successor 0),(7000,.both 1 2),(13999,.both 4 5),(6485,.successor 5)],0x10000001193bb95a100000010ae17345100000010cb9ab5b10000000f1d9377510000001427697d310000000f1d8c69310000000f1da54f210000000d6f9f60310000000a13c306510000000865c42e910000000865cd9fc100000006b7d017710000000f1d8f5f310000000d6fa1cc610000000ce04905610000000b325b729100000006b7d170010000000509dd14010000000d6fafe8910000000bc1ab492100000006b7d839310000000509dc00610000000865c47371000000035be8b801000000035be7a461000000000000000,0x21080000,4⟩,
  ⟨⟨[0,0,1,1,5,3,13,127],⟨[0,1],[]⟩⟩,[(19451,.height 7),(32911,.vote 1 2),(47639,.vote 4 5)],0x100000013907a69010000001163fb08010000001163fb08010000000f377ba70100000013907a69010000000f377ba7010000000f377ba7010000000d0afc46010000000d0afc46010000000ade7ce5010000000ade7ce50100000008b1fd84010000000d0afc46010000000ade7ce5010000000ade7ce50100000008b1fd840100000008b1fd840100000006857e23010000000d0afc46010000000ade7ce50100000008b1fd840100000006857e230100000006857e23010000000458fec201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,15,2],⟨[0,1],[]⟩⟩,[(8109,.height 7),(29316,.vote 1 2),(25345,.vote 4 5),(9860,.vote 5 6),(14789,.vote 6 7),(165,.successor 3),(2408,.both 4 5),(4485,.both 5 6),(5524,.nested 6 7)],0x10000000874daf5d100000007788f54610000000660b516a1000000065ae59651000000089847fea100000006d1b8cea100000005a701bec100000005c6ee77a1000000047d2351a1000000040b50e83100000003d651f5c100000003775ef3610000000480952b3100000003a8c7a14100000003a46b9bd100000002e38c6161000000024fa6431100000001bbb9782100000002e360dd910000000171b08ae10000000171c94ec10000000093ea3601000000054752ccd10000000494fc466100000003c147a35100000004381adba10000000377459fa100000002059d2b3100000001bba05161000000027ae16e3100000001ed08ff4100000001e8acf9d10000000171c2da6100000000dddcbc110000000093e50c2100000001bb967b410000000093d639210000000093ea0901000000000000000,0x1000000000f018980a0200800000000003820000000000003c40e02000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,15,3],⟨[0,1],[]⟩⟩,[(8034,.height 7),(31973,.vote 1 2),(25630,.vote 4 5),(9483,.vote 5 6),(12414,.vote 6 7),(163,.successor 3),(2385,.both 4 5),(4444,.both 5 6),(5473,.nested 6 7)],0x1000000081278a8110000000766c9596100000006518a87f1000000064bc706e10000000884113aa100000006c1af60a10000000599bfe1b100000005b95916e100000004727974510000000401b2b6a100000003cd563211000000036f3b7d210000000475c0dd91000000039ffb6331000000039bb7b87100000002dca64141000000024a1ec20100000001b79e3f0100000002dca5ded1000000016e595de1000000016e4dc20100000000928aa601000000048a141b6100000003b8571be1000000042e3f75a1000000036f2e7ee10000000200cd71a100000001b79b8b210000000274db989100000001e85b713100000001e417c671000000016e4ba24100000000dbc42301000000009288f30100000001b793a5e1000000009289a5210000000092805ba1000000000000000,0x380040070188c0403000000000001c0181000000002000f0e238c981902030000c000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,5,3,15,5],⟨[0,1],[]⟩⟩,[(11439,.height 7),(34816,.vote 1 2),(20674,.vote 4 5),(6323,.vote 5 6),(9000,.vote 6 7),(233,.successor 3),(3396,.both 4 5),(6327,.both 5 6),(7793,.nested 6 7)],0x10000000b46b4d8310000000a1a8bd52100000009de390a2100000008f70af2310000000bb0526821000000092f1c042100000008d82d31c100000008263e3ae100000006c495522100000005b482dc5100000005d933a5c100000004e3c449a100000005d3f97a1100000005295b6fc100000004b3af540100000004131f02b100000003429534f10000000271e4c6e100000004130ca2d1000000020989ecd10000000209894b2100000000d0a0340100000005cb180621000000054c3a0831000000052d5c47c100000004e3bd6ae1000000038214822100000002da52265100000002ff02efc10000000271e3ada100000002b77ad3c100000002098e80b1000000013904b2f100000000d0a45ee10000000271d04e4100000000d09aefe100000000d09a6e81000000000000000,0x60020000300000e04b080008003002,6⟩,
  ⟨⟨[0,0,1,1,5,3,15,7],⟨[0,1],[]⟩⟩,[(7691,.height 7),(30842,.vote 1 2),(1482,.vote 3 4),(27212,.vote 4 5),(9875,.vote 5 6),(10963,.vote 6 7),(156,.successor 3),(2284,.both 4 5),(4254,.both 5 6),(5240,.nested 6 7)],0x10000000813f071a1000000074a1c0ec1000000066bb169a1000000068623956100000007dc033341000000062cdb3941000000055c7847c1000000057ac1f6410000000441cc5e8100000003d5de11a100000003a3b536410000000349a61fc100000004049c0be100000003a2d6c7c10000000329681d3100000002bd6b2a51000000023118276100000001a4d668c100000002bd3bde81000000015e95eed1000000015eae4de1000000008c3f5201000000040f06a4610000000349c4ae4100000001eb0072a100000001a4e829c100000001fe18d1c1000000015eccdd5100000000d279da61000000008c57c4c100000001a4bd6001000000008c38a041000000008c4c1f81000000000000000,0x78031301006000000003c1c4e0200000000007803998e3260640600c0001c1000000003c1000000002,9⟩,
  ⟨⟨[0,0,1,1,5,3,15,9],⟨[0,1],[]⟩⟩,[(9469,.height 7),(30398,.vote 1 2),(30733,.vote 2 3),(10914,.vote 4 5),(3903,.vote 6 7),(2858,.both 4 5),(5324,.both 5 6),(6401,.nested 6 7)],0x10000000836f2bc8100000007393e536100000006bec5b6a1000000061f233aa100000009327275a100000006b90f3e21000000067bf1c3f1000000057c5da2610000000494ee906100000003d2e2d8a1000000043c484191000000036dc1f37100000004ab61c6a100000003d2f1eb610000000452bdfaf1000000036dce8311000000024c4cb781000000020eb07b01000000036dad5eb100000001b6d61bb100000001b6e2ab5100000000af8d6801000000061c7869b10000000452a29a3100000004037af151000000036db7b271000000022da0099100000001b6e06f71000000024415c2f100000001b6ecff1100000000af95ab01000000020e96e3c100000000af8447c100000000af8e5441000000000000000,0x43008608c000040081000801868a0e800000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,15,11],⟨[0,1],[]⟩⟩,[(7784,.height 7),(28894,.vote 1 2),(38207,.vote 2 3),(7041,.vote 4 5),(9589,.vote 6 7),(1663,.both 4 5),(3098,.both 5 6),(3724,.nested 6 7)],0x1000000075258c741000000067da80c9100000005faadf6d100000005460f7411000000074dd214f100000005906aa4f1000000052eb3250100000004971413f1000000046c5acbf100000003c004ae7100000003c81198a100000003441ba31100000004c01ac15100000003c00b3511000000040a6665f10000000344211341000000029bab1e210000000236c06c4100000002a16b958100000001a20fedc100000001a2155df100000000e850a8010000000283dbe3d100000001feada6d100000000ff51ff110000000151746df100000000ff576f4100000000661f1c4100000001326bcfa10000000066227ca1000000006626d661000000000000000,0x6060018a07002c0c08000180034820000300018b1076040004010000200800002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,5,3,15,13],⟨[0,1],[]⟩⟩,[(8153,.height 7),(29101,.vote 1 2),(28076,.vote 4 5),(12382,.vote 5 6),(13423,.vote 6 7),(1737,.both 4 5),(3236,.both 5 6),(3891,.nested 6 7)],0x100000007fe2f3311000000071f61f5a100000006c78268b1000000062f51916100000008efc42aa1000000071d3f74a100000006ef6d19b1000000064fd1bbe100000004edaf8a1100000004409477a100000004ddf0f691000000041bcf4b2100000004b38c331100000003ee8f38f1000000040493e7b1000000036c7e4d8100000002bc89dc8100000002527f590100000002c0ef441100000001b633d96100000001b636ab4100000000f3dfa40100000002a5feb7b10000000280532be100000001886238910000000140305f21000000010acf3381000000006ac01101000000014012f8e1000000006ab03d21000000006ab27ea1000000000000000,0x6022a410c0400000000001c19610300000000007062c4a0600201000180000000000c00000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,15,15],⟨[0,1],[]⟩⟩,[(7126,.height 7),(28680,.vote 1 2),(28096,.vote 4 5),(14165,.vote 5 6),(16160,.vote 6 7),(1131,.both 4 5),(2108,.both 5 6),(2534,.nested 6 7)],0x100000007702d79f100000006ab1cbea10000000671e34cd100000005dacd8fe1000000080d8759a10000000675c695a1000000060f6fc15100000005bc06182100000004d560d4f10000000430abcaa10000000472ed497100000003e4c6f061000000046b863fe100000003bf2ae7d100000003ba6933f100000003236c202100000002cc031b41000000025300de81000000024d1a73c10000000191cf46c10000000191b3cbc10000000106c1a00100000001a0ff982100000000d082106100000000adb4617100000000457d9e8100000000d086bca1000000004586d36100000000457915e1000000000000000,0xc0451006808002000000000000e0060103000000800010000e031312c0c10020008000018000000000000700400000000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,5,3,15,21],⟨[0,1],[]⟩⟩,[(935,.height 5),(935,.height 6),(3628,.height 7),(23771,.vote 1 2),(5698,.vote 3 4),(31404,.vote 4 5),(18870,.vote 5 6),(14761,.vote 6 7)],0x100000006bf15ca010000000621c93c010000000621c93c0100000005847cae010000000621c93c0100000004e730200100000004e73020010000000449e39201000000042f236d010000000391d6df0100000003ac970401000000030f4a7601000000034196700100000002bf0a070100000002bf0a0701000000023c7d9e0100000002573dc30100000001d4b15a0100000001bd258501000000013a991c01000000013764cc0100000000cf98880100000000f0c14d0100000000bb41030100000000d601280100000000a080de010000000050406f010000000035804a010000000035804a01000000000000000,0xc8049210920148000002080000000080000000005ff848a24fe108028008003c00000200000bfe1908433f842085001a4005f8000000dff848000000000000000037ff0c8840000000000000000002,17⟩,
  ⟨⟨[0,0,1,1,5,3,15,23],⟨[0,1],[]⟩⟩,[(492,.height 5),(492,.height 6),(3858,.height 7),(23557,.vote 1 2),(5273,.vote 3 4),(30512,.vote 4 5),(19465,.vote 5 6),(16350,.vote 6 7)],0x10000000629e95001000000059f617201000000059f6172010000000514d99401000000059f617201000000048a51b601000000048a51b60100000003ffc9d80100000003f1b6540100000003672e7601000000037541fa0100000002eaba1c01000000033cf3ea0100000002c07f900100000002c07f900100000002440b360100000002521eba0100000001d5aa6001000000019184160100000001150fbc01000000014b22820100000000dcc1ac010000000062889c010000000054751801000000002a3a8c01000000001c270801000000001c270801000000000000000,0x6bfff8a4149213ff09200890800003d268e000000002ffe0000000000003dda7fffc7b4c7a25da7fffc7421f805f4803f4801eedffffe34800001efffff0900000f76a7fff8fb4c1d321bb4ffff1d0c3e48be9007ec9860f76bfffe3a4000001fbdda7ffff1f698c37fff007800f001dfff800000eff000007efbdda7fffe3f698e8effffe00fa007d2007bffffc2000007bffff84800000002,31⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,5,3,15,29],⟨[0,1],[2]⟩⟩,[(38896,.vote 1 2),(26699,.vote 4 5),(11686,.vote 5 6),(8600,.vote 6 7),(381,.nested 2 3),(3373,.both 5 6),(6745,.late 2 7),(3620,.late 2 8)],0x10000000a0a39409100000008eb7f24e1000000077539e96100000007ab8209d10000000a592589c1000000088c210c210000000707ac3d8100000007485533a100000005d942cb4100000005620876b10000000555e8116100000004dadeff610000000464c8a1f10000000380208f9100000003b12def1100000002d4fa772100000003188ee391000000026d68cb21000000033caee6d10000000205e91f610000000136b5040100000000cf2358010000000280ec5d61000000026d74f76100000000cf221b2100000000cf30c121000000000000000,0x8000000000000000000000000004000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,15,29],⟨[0,1,2],[]⟩⟩,[(1654,.height 6),(3486,.height 7),(26516,.vote 1 2),(6060,.vote 3 4),(31245,.vote 4 5),(18221,.vote 5 6),(11990,.vote 6 7),(827,.both 5 6)],0x100000005d886f14100000005ca9d59c1000000054578754100000005d50c8b6100000004aeef936100000004a48061c1000000041be1176100000003f64e5ee10000000364fd15d1000000037e6369c100000002eecf53a1000000031a874cf1000000029f21f1f1000000029f21f1f1000000022579c9e1000000023b65b7f100000001c1bd8fe100000001aa3451b1000000012d11c3c1000000012b34ae0100000000c778740100000000c43dd3c1000000009865f7a10000000032cca7e10000000032cca7e1000000000000000,0x4049309201490000e1b1c000000040000001d231436088006e003c2107000007a4840c03008004002,10⟩,
  ⟨⟨[0,0,1,1,5,3,15,31],⟨[0,1],[2]⟩⟩,[(39542,.vote 1 2),(1349,.vote 2 3),(28576,.vote 4 5),(10152,.vote 5 6),(5653,.vote 6 7),(90,.nested 2 3),(3594,.both 5 6),(7187,.late 2 7),(3858,.late 2 8)],0x10000000addd6992100000009aa0a27c10000000831d1ba8100000008629ea1a10000000ad9c7e96100000009051eb141000000077dc8bfc100000007c2aebf410000000668bed16100000005e0a77b6100000005af8f7aa1000000052c73b8c100000004e2e4d36100000003cd112b2100000003d8a77a210000000304998841000000035eb05521000000029638b24100000003730c82a10000000227e71751000000014b22820100000000dcc1ac0100000002962eb4c100000000dcb55a4100000000dcc40041000000000000000,0x100000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,15,31],⟨[0,1,2],[]⟩⟩,[(1142,.height 6),(3641,.height 7),(26041,.vote 1 2),(6243,.vote 3 4),(30948,.vote 4 5),(18480,.vote 5 6),(12934,.vote 6 7),(571,.both 5 6)],0x1000000058da8fc4100000005840de4c10000000504d13f41000000058b423661000000047992bc6100000004725e6ac100000003f0baff6100000003d6c9c6e1000000034f256cd10000000360aef0c100000002da3df9a1000000031bbc43f100000002a33aa7f100000002a33aa7f1000000022bec6ee1000000023b0f2cf100000001c3c0f3e100000001903204b100000001167d05c1000000013882710100000000d056f60100000000693917a100000000231307e100000000231307e1000000000000000,0x1c0692a054900921c0000fa3eea9f8010000000c0000000fd23f3a1be3058006fc007f49e1e07c00001fd278703e00f800f0003c0002,14⟩,
  ⟨⟨[0,0,1,1,5,3,15,35],⟨[0,1],[]⟩⟩,[(4332,.height 6),(12315,.height 7),(31858,.vote 1 2),(39648,.vote 4 5),(6378,.both 4 5),(2954,.successor 5),(2515,.slope 6 7)],0x10000000dbd7b73a10000000c432264c10000000a125d26610000000a125861c10000000e53d03f710000000a9b43b57100000009391880c1000000086a79b271000000063efdac21000000057b1e7b410000000565b9068100000004a1d9d5a100000008ee0b5f810000000702f9d95100000007fe989971000000062f0e90e100000003f36dc801000000031f834b01000000055af706c1000000024b86fa4100000003d36258510000000187bb3401000000069ba78ba10000000519f16761000000054069fab100000003d374a7d1000000024baec7010000000187c9da010000000187c6ac41000000000000000,0xf1962709995524c000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,5,3,15,39],⟨[0,1],[]⟩⟩,[(3908,.height 6),(12606,.height 7),(32106,.vote 1 2),(39238,.vote 4 5),(6327,.both 4 5),(2931,.successor 5),(2884,.slope 6 7)],0x10000000d69bf59710000000bf270802100000009c614fc1100000009c61d11210000000e36a0b6210000000a85b06a210000000903c2e41100000008595cfb2100000005fa88a8b100000005383e246100000005383690b10000000475ec0c6100000008e9394c8100000006bce61e310000000826e7348100000005fa94063100000003b3a0c60100000002f14eae0100000005501b8d210000000246e0d06100000003cb88ca310000000184958a01000000050f79621100000003cb9b19b10000000246f648010000000184a430010000000184a4b161000000000000000,0x1c659329331210c000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,15,43],⟨[0,1],[]⟩⟩,[(3432,.height 6),(13062,.height 7),(32665,.vote 1 2),(38243,.vote 4 5),(6319,.both 4 5),(2927,.successor 5),(3351,.slope 6 7)],0x10000000de44764010000000c6d696c310000000a217208a10000000a41c5c5310000000e3240c3e10000000a82756fe100000008bda4f5910000000856d1c8e10000000657134a4100000005b557a27100000004f3463731000000043131fc6100000009ddb4285100000007bae99b91000000079be5964100000005b55ef57100000004313a180100000002ad126b01000000054e8c2d2100000002463e646100000003ca6b5d7100000001842f00010000000533e942c100000003ca590df10000000184205a01000000018426e461000000000000000,0x7196591b2446000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,15,47],⟨[0,1],[]⟩⟩,[(3414,.height 6),(12982,.height 7),(32973,.vote 1 2),(38111,.vote 4 5),(6281,.both 4 5),(2910,.successor 5),(3329,.slope 6 7)],0x10000000dcf86af310000000c5ae585810000000a1265aa610000000a328c27810000000e1cb603510000000a72863b5100000008b0b3a2f1000000084a2cdd51000000064dcb61c100000005ad046a4100000004ec195a51000000042b2b9ba100000009ec28969100000007af640df100000007d546af7100000005acf21ac1000000042b22090100000002a94b9f0100000005467c84e10000000242cb31a100000003c491b0c10000000181d66a0100000003c491b0c10000000181d66a010000000181d156a1000000000000000,0x7196b236488c00000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,15,55],⟨[0,1],[]⟩⟩,[(4785,.height 6),(8829,.height 7),(38727,.vote 1 2),(45637,.vote 4 5),(2022,.slope 6 7)],0x10000000b1b58f9010000000995d90f0100000009b30f73c1000000081d54e0010000000b07df608100000007fcdf8c81000000081d54e00100000006775fa281000000073cffad0100000005b77fc30100000006376a580100000004b1ea6e01000000073cffad0100000005b77fc30100000006376a580100000004b1ea6e010000000431ffd901000000033d1fdc0100000003cdbfc90100000002483fdf0100000002483fdf0100000001857fea0100000002483fdf0100000001857fea01000000000000000,0x71210000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,15,63],⟨[0,1],[]⟩⟩,[(4381,.height 6),(9512,.height 7),(41508,.vote 1 2),(42033,.vote 4 5),(2566,.slope 6 7)],0x10000000b5591c20100000009c816630100000009e5e696c10000000847db1b010000000b41b19f810000000826bae1810000000847db1b0100000006993f828100000007cecea421000000064216470100000006400e420100000004b292e30100000007cecea421000000064216470100000006400e420100000004b292e30100000004b7a6ef81000000032a2b908100000003e1a21e0100000002542e120100000002542e1201000000018d740c01000000018d82b201000000000000000,0x30100000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,15,79],⟨[0,1],[]⟩⟩,[(14230,.height 7),(26928,.vote 1 2),(22507,.vote 4 5),(12124,.vote 5 6),(395,.both 1 2),(2700,.successor 3),(5765,.both 4 5),(10741,.both 5 6),(4610,.successor 6)],0x10000000d122a8f910000000bf721b3a10000000a89b408210000000a111d53b10000000ca815e0a10000000a1102d4e100000007fddd7431000000095ff81701000000071fb19f1100000005eab4fb5100000005399a9c310000000539979a81000000071f9f940100000005eaae3131000000051f3fb8c1000000051f47f80100000003266bd3110000000275564e2100000007e01963c1000000046ac2eed1000000046aba7221000000022675f80100000004266b24a1000000016225fa4100000001621f3021000000000000000,0x24010800000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,15,95],⟨[0,1],[]⟩⟩,[(14239,.height 7),(15731,.vote 1 2),(39166,.vote 4 5),(24064,.vote 5 6),(6800,.wait 5 6 5)],0x10000000deb282a010000000c66064b010000000c1d0793010000000abc6510010000000ebff488010000000b91316e010000000b4832b60100000009e790330100000008ee4479010000000769229a0100000008196f9c0100000006944dbd01000000060d5bbe01000000052b8e9101000000054bfb59010000000477267c010000000415e0240100000003410b470100000008ee227d01000000060e72cb8100000004c624a701000000032ec31a0100000001a998bc01000000000000000,0x124800000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,5,3,15,111],⟨[0,1],[]⟩⟩,[(20056,.height 7),(24025,.vote 1 2),(29817,.vote 4 5),(480,.successor 0),(6525,.both 1 2),(13051,.both 4 5),(6046,.successor 5)],0x100000010631772310000000f8ce924b10000000fa844ab710000000e17837b9100000012ca0aa7f10000000e178b2db10000000e177107010000000c86ae44910000000964f5da7100000007d42afbd100000007d4223601000000064355c4d10000000e17812b110000000c86a613e10000000c011295010000000a70377dd1000000064351380100000004b27cea010000000af5d90da100000004b2808de100000007d42a12d10000000321a89c010000000321ac3fe1000000000000000,0x24208000000,4⟩,
  ⟨⟨[0,0,1,1,5,3,15,127],⟨[0,1],[]⟩⟩,[(18272,.height 7),(31738,.vote 1 2),(49990,.vote 4 5)],0x10000001260e52001000000105621000100000010562100010000000e4b5ce0010000001260e520010000000e4b5ce0010000000e4b5ce0010000000c4098c0010000000c4098c0010000000a35d4a0010000000a35d4a001000000082b1080010000000c4098c0010000000a35d4a0010000000a35d4a001000000082b108001000000082b10800100000006204c60010000000a35d4a00100000006204c600100000006204c60010000000415884001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,21,2],⟨[0,1],[]⟩⟩,[(1711,.height 5),(5189,.height 7),(27823,.vote 1 2),(4316,.vote 3 4),(25959,.vote 4 5),(10695,.vote 5 6),(18384,.vote 6 7),(570,.successor 2),(1594,.both 3 4),(1024,.successor 4),(2735,.wait 6 7 7)],0x1000000077c4ef92100000006c337ca21000000069a486b610000000616de32010000000655a10e41000000050566d64100000004e8136ae10000000455fb3d4100000004c75771c100000004086090310000000397c838a100000002f70216c100000003f40d9a610000000375a6b8a100000002952319e10000000216ab3de1000000027884a6f1000000019819ea8100000002a4a6e5c1000000020e5fc0c100000001ac1343b1000000013c40ded1000000013c43c821000000009b19384100000003dcb8ae4100000003712e1b61000000030f6018c1000000024b75592100000001e9965c4100000001e9884b510000000125b66e010000000187a8b9610000000156ce73c100000000c3d771210000000092ec314100000000f4c59a510000000061e77a0100000000f4c59a510000000061e77a010000000061e9ce41000000000000000,0x1c0220030001cc3803c000800000000000001e0e0807801e0006000300000000000001f01c48078007ce0e03c004380000003c0c018180000000000f03001c0e0200200000002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,5,3,21,3],⟨[0,1],[]⟩⟩,[(1727,.height 5),(5213,.height 7),(27665,.vote 1 2),(4356,.vote 3 4),(26257,.vote 4 5),(10767,.vote 5 6),(18038,.vote 6 7),(576,.successor 2),(1608,.both 3 4),(1033,.successor 4),(2760,.wait 6 7 7)],0x10000000777c3450100000006cc79ba8100000006a2606f01000000061e690901000000065d544081000000050b45488100000004ed976701000000045acfb30100000004cd353781000000040d279dc1000000039b94540100000002f9fc520100000003f80ddf810000000378f5520100000002973a7e8100000002182dd601000000027aee10c100000001992bb20100000002a80d8d61000000021127188100000001adad8c81000000013d7e7781000000013d6f9941000000009b2cec0100000003797371810000000316886d010000000250fb228100000001ee1c030100000001ee0a63c10000000128758e01000000018b5a2f810000000159d8180100000000c5b3ba8100000000943d880100000000f6fdc2c10000000062d1da0100000000f6fdc2c10000000062d1da010000000062c5f501000000000000000,0x7008800c000730e00f0002000000000000007838201e00780030003000000000f80e2c01e000f38380780087000000078180303000000000f03080e07010010002,10⟩,
  ⟨⟨[0,0,1,1,5,3,21,5],⟨[0,1],[]⟩⟩,[(11374,.height 7),(47107,.vote 1 2),(16467,.vote 3 4),(11378,.vote 4 5),(2884,.vote 6 7),(100,.both 3 4),(1470,.both 5 6),(9220,.nested 6 7)],0x10000000a7f1a8db1000000093cfe115100000008f40e874100000008bdd1f3b10000000930aade1100000006ab90621100000005e47f384100000005a813f3f100000004812c0c61000000043b84ed31000000046587c1210000000426052471000000079e6b5621000000074c652ae10000000567498ba10000000490f30fe1000000034e77ba41000000033c0a32c1000000016620df21000000011a4b0f310000000150a11661000000010aefc8f1000000008789c101000000007b40bc0100000006f08ec14100000006d90c3981000000045c402e41000000043e8ef5c1000000033068dde1000000030c8e0bc1000000031ae9152100000002fa208441000000059d0298e1000000035cd139e10000000251d1bfc1000000024588bac100000000909e6ca1000000006694e9c10000000081432661000000005a4be4c10000000006248281000000000000000,0x40000e78001003c29e0e7a301c000,10⟩,
  ⟨⟨[0,0,1,1,5,3,21,7],⟨[0,1],[]⟩⟩,[(2005,.height 5),(2870,.height 6),(3028,.height 7),(29724,.vote 1 2),(5519,.vote 3 4),(27772,.vote 4 5),(11992,.vote 5 6),(14355,.vote 6 7),(1868,.both 3 4),(865,.successor 4)],0x1000000082ce24a81000000074eb4974100000007c16b5c6100000006f812148100000006dbf61bc10000000582a2c9c100000005bbff756100000004f2a62d81000000058baf2a41000000049c142ee10000000429549c01000000035ff8c201000000040d2ccd4100000003efe7598100000002b3d51dc1000000025d35908100000002cfff6be100000001cd410e01000000031ac85d81000000025c1a1a4100000001f7fbc6810000000167fcfb81000000016802706100000000ad4378010000000395c0bc81000000023d984d81000000023da80ae100000001582e5a0100000001917b358100000000ac0ce481000000011ed6bfe10000000072ba1e01000000011ed6bfe10000000072ba1e010000000072be7b81000000000000000,0x404031080c0200000006140181c0000000181880700e31181c210003100202000003880180c000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,1,5,3,21,9],⟨[0,1],[]⟩⟩,[(2070,.height 5),(2070,.height 6),(2070,.height 7),(17518,.vote 1 2),(20234,.vote 2 3),(21788,.vote 3 4),(19378,.vote 4 5),(6299,.vote 5 6),(8572,.vote 6 7)],0x100000007a25d620100000006f0b1fc01000000063f069601000000058d5b3001000000063f06960100000004dbafca0100000004dbafca01000000042a04640100000003b39220010000000301e6ba01000000037858fe0100000002c6ad980100000003b392200100000002c6ad980100000002503b540100000001d9c91001000000019e8fee01000000016356cc010000000201447c01000000018ad23801000000018ad2380100000001281daa0100000000b1ab6601000000007672440100000003b392200100000002c6ad980100000002c6ad980100000002503b540100000001d9c91001000000016356cc0100000000ece4880100000000b1ab6601000000007672440100000000b1ab66010000000076724401000000000000000,0x80030030010000001820303040000c06470180800300000180200002,7⟩,
  ⟨⟨[0,0,1,1,5,3,21,11],⟨[0,1],[]⟩⟩,[(1638,.height 5),(1638,.height 6),(1638,.height 7),(16487,.vote 1 2),(23836,.vote 2 3),(22753,.vote 3 4),(18932,.vote 4 5),(6798,.vote 5 6),(6281,.vote 6 7)],0x1000000060a7f5201000000057de81c0100000004f150e6010000000464b9b00100000004f150e60100000003d8227a0100000003d8227a01000000034b8b440100000002edd12001000000026139ea0100000002bef40e0100000002325cd80100000002edd1200100000002325cd80100000001d4a2b4010000000176e8900100000001480b7e0100000001192e6c01000000019c66380100000001386c780100000001480b7e0100000000ea515a01000000008c973601000000005dba240100000002325cd80100000001d4a2b40100000001192e6c0100000000bb744801000000008c973601000000005dba2401000000005dba2401000000000000000,0x410484008000010000000001040e03040000002044331308c0804000800800004004000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,21,13],⟨[0,1],[]⟩⟩,[(1807,.height 5),(1807,.height 6),(2731,.height 7),(24375,.vote 1 2),(12164,.vote 3 4),(31929,.vote 4 5),(13426,.vote 5 6),(11761,.vote 6 7)],0x1000000074c30d6010000000696a8ab010000000696a8ab0100000005e12080010000000696a8ab01000000052b985501000000052b9855010000000476102a01000000040eaa7001000000035922450100000003c087ff01000000030affd40100000003a744b60100000003256f680100000002a39a1a010000000221c4cc0100000001ee11ef01000000019fef7e01000000022098810100000001b996e001000000019ec33301000000014495430100000000ea675301000000009c44e201000000026c625c010000000204fca201000000019d96e8010000000136312e01000000009b189701000000006765ba01000000009b189701000000006765ba01000000000000000,0x500100000894600600100000000000c4401c01d001000800044a00e007310c01c04200190004040000000c800300c00000000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group54 : List Query := [
  ⟨⟨[0,0,1,1,5,3,21,15],⟨[0,1],[]⟩⟩,[(1262,.height 5),(1262,.height 6),(2365,.height 7),(18931,.vote 1 2),(9585,.vote 2 3),(16674,.vote 3 4),(26163,.vote 4 5),(13574,.vote 5 6),(10183,.vote 6 7)],0x10000000641be630100000005b5de48010000000529fe2d01000000049e1e12010000000529fe2d0100000004123df70100000004123df70100000003865ddc01000000033e27880100000002b2476d0100000002fa7dc101000000026e9da601000000035db62501000000028e2c4301000000022667520100000001bea26101000000019a8737010000000156dd700100000001cee5770100000001646aad01000000016b314b8100000001036c5a8100000000cafd55010000000087538e0100000001690fa40100000000d8a2fc01000000006c517e0100000000483654010000000048365401000000000000000,0x680a98004050000609900000100000000000000000180890131013000000000001d044c066250666240200000600000000000001904002004000000000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,21,21],⟨[0,1],[]⟩⟩,[(2678,.height 5),(5172,.height 7),(22457,.vote 1 2),(24441,.vote 2 3),(26771,.vote 3 4),(8403,.vote 4 5),(5442,.vote 6 7),(2494,.both 3 4),(2142,.nested 6 7)],0x10000000842509f210000000766f819810000000620082ac1000000059b4cacc1000000058b9b02e1000000045921fae10000000449df8d4100000003c5240f410000000585ed7f3100000004b99872a100000003fcd291010000000330800c410000000463c075810000000331518cc1000000023bc51ce100000001f4657341000000033073653100000001f3f6b9010000000363ed7ef100000002cfb78321000000021d0018010000000198449a01000000019837f2f100000000ad60c401000000034ab7073100000002b17626a100000001febebb81000000017f0e2241000000017f017b31000000009935310100000001feba8921000000017f0aa2f100000000e5dac60100000000993c840100000000993264c1000000000000000,0xc4600088450c0c00000000088500018a02287143060000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,21,23],⟨[0,1],[]⟩⟩,[(1749,.height 5),(1749,.height 6),(3284,.height 7),(20630,.vote 1 2),(27237,.vote 2 3),(30608,.vote 3 4),(5542,.vote 4 5),(7572,.vote 6 7),(1629,.both 3 4)],0x1000000073308117100000006746c280100000005797f5de100000004e98092e1000000050e97451100000003e7bbdf1100000003e7b9e7a10000000357bb1ca100000004a22587e100000003f61108b1000000037c0d7a8100000002cff9f701000000046a123b8100000003433ac4610000000273801f910000000215896c2100000002cff50c6100000001dbe70e0100000003011757d1000000024614a7b100000001f7fbc6810000000167fcfb810000000167f810e100000000bbe9780100000001c254a0b100000000fa324b0100000000fa2d60610000000064141e0100000000fa2d60610000000064141e010000000064102f21000000000000000,0x71300028712860c0000000011100000640045138a1860000080000100002,7⟩,
  ⟨⟨[0,0,1,1,5,3,21,29],⟨[0,1],[]⟩⟩,[(568,.height 5),(568,.height 6),(3423,.height 7),(16126,.vote 1 2),(13180,.vote 2 3),(19529,.vote 3 4),(22438,.vote 4 5),(13350,.vote 5 6),(10819,.vote 6 7)],0x1000000063e23890100000005bbb46c010000000539454f0100000004b6d632010000000539454f010000000434671501000000043467150100000003b1f7f801000000039177a801000000030f088b01000000032f88db0100000002ad19be0100000003e3264d0100000002fec86301000000028c996e01000000021a6a7901000000020a2a510100000001a83b840100000001874d570100000001770d2f0100000001151e62010000000104de3a010000000125cc670100000000c3dd9a010000000082014001000000006180f00100000000208050010000000030c078010000000020805001000000000000000,0x2030800d50a1000e6858060080000400000000f0807c07c018001000f050078e0b05e28c0c05c0003c008100003c00c0c000000002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated54 : group54.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group55 : List Query := [
  ⟨⟨[0,0,1,1,5,3,21,31],⟨[0,1],[]⟩⟩,[(253,.height 5),(372,.height 6),(3477,.height 7),(15900,.vote 1 2),(13688,.vote 2 3),(19082,.vote 3 4),(22006,.vote 4 5),(13913,.vote 5 6),(11309,.vote 6 7)],0x100000005c36df601000000054e12040100000004d8b6120100000004635a200100000004d8b6120100000003edfe2e0100000003edfe2e010000000378a23c010000000366c0990100000002f164a7010000000303464a01000000028dea580100000003c9cd0b0100000002ed8f3501000000027f704a010000000211515f010000000206acc30100000001a332740100000001b9576601000000014ea01001000000014ea0100100000000e3e8ba01000000012a6eed0100000000c6f49e0100000000390c7e010000000015493801000000000e7a0e01000000000000000,0x3e0584001f9e85f02c007f3e0bf00fc00b000001e0100000000ff0f081ffa783fe9c07f0000fc0001fe0f440ff8fe0bfc17fc7d1fc0fe00bf807007fc381f81f807801c03fe1c03f81fc03e001e00002,15⟩,
  ⟨⟨[0,0,1,1,5,3,21,35],⟨[0,1],[]⟩⟩,[(5127,.height 6),(7773,.height 7),(33912,.vote 1 2),(5615,.vote 3 4),(29872,.vote 4 5),(2857,.both 1 2),(1709,.successor 2),(4776,.both 3 4),(5713,.both 4 5),(2647,.successor 5)],0x10000000a44162b7100000009bd71e411000000092acd464100000008981a63f10000000898140e11000000064d65eed100000005bac0ca0100000005280f22b100000006e02f7e21000000064d7dd6d1000000049571d51100000003d1da6a9100000006dff8d321000000064d4f8cd1000000049546269100000003d1bdbc110000000528143e8100000002dd5a09810000000495725c1100000003d1db3511000000024ab4e87100000001b80519a100000002dd5ab24100000001254fe40100000004955553910000000402ac6741000000024aa685f100000001b7fe4da100000002dd6d01c100000001255e8a0100000001255f1101000000000000000,0x3210e00000000020000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,21,39],⟨[0,1],[]⟩⟩,[(5769,.height 6),(7917,.height 7),(36482,.vote 1 2),(2338,.vote 3 4),(29903,.vote 4 5),(5432,.both 1 2),(5374,.both 3 4),(4638,.both 4 5),(2148,.successor 5)],0x100000008efaba341000000086173ed810000000c0991bee100000009554c852100000007d699970100000005cd4af10100000007ff3cf76100000005cd4e7e6100000009805e0cc100000007176adb510000000628bab311000000044c4688e100000006e09531c100000007178f1331000000044c5bfe01000000044c576fc100000005cd78852100000003394317010000000628ba6ae1000000044c464b0100000003535daf6100000001ef1809c1000000033942e371000000014a1ad60100000004835a4ec100000001ef268681000000033942e371000000014a1ad601000000014a1aacc1000000000000000,0x400c000020000018000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,21,43],⟨[0,1],[]⟩⟩,[(6144,.height 6),(6144,.height 7),(46296,.vote 1 2),(9209,.vote 3 4),(32206,.vote 4 5)],0x10000000babfb18810000000a4c6b1881000000099cf0000100000008ed2800010000000a4cb80001000000078d98000100000006ddd00001000000062e080001000000062e080001000000057e400001000000057e4000010000000493e0000100000006ddd00001000000062e080001000000057e4000010000000493e000010000000493e00001000000036ee80001000000036ee8000100000002bf20000100000002bf200001000000020f580001000000020f580001000000015f90000100000002bf200001000000020f580001000000015f900001000000000000000,0x100000001a80000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,21,47],⟨[0,1],[]⟩⟩,[(6419,.height 6),(6419,.height 7),(33182,.vote 1 2),(13917,.vote 3 4),(33644,.vote 4 5),(6419,.both 1 2)],0x100000008c4488b51000000081a21ecc10000000caf9aa791000000095370150100000009a46d53a1000000068fd685e100000009f65d7a510000000674d7710100000008bd88c61100000005bd31480100000007a6afa5f100000004c853bc01000000063ac336910000000674d7710100000004e352d0e100000004c853bc0100000004c853bc0100000003963ecd010000000562416fb100000002de98a4010000000468e40ae10000000226f27b010000000226f27b01000000016f4c52010000000226f27b01000000016f4c5201000000000000000,0x8000000000001200000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,21,55],⟨[0,1],[]⟩⟩,[(6407,.height 6),(6407,.height 7),(45989,.vote 1 2),(35230,.vote 4 5),(5968,.both 3 4)],0x10000000a450f470100000008e2ff7e0100000008fc166c010000000844c827010000000774681c0100000005ecace80100000005ecaa540100000005355c0f010000000897a4ca0100000007e056850100000005ba72280100000004c609cc01000000077462f40100000006d62b9d01000000047e105e0100000003c6bf85010000000671b8b101000000039487590100000005ba6d000100000004c602100100000002dd3914010000000225eacf01000000039480e701000000016e9c8a01000000039480e701000000016e9c8a01000000016e976201000000000000000,0x20080000000000180000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated55 : group55.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group56 : List Query := [
  ⟨⟨[0,0,1,1,5,3,21,63],⟨[0,1],[]⟩⟩,[(6140,.height 6),(6140,.height 7),(32943,.vote 1 2),(14608,.vote 3 4),(34029,.vote 4 5),(6140,.both 1 2)],0x10000000862bc7a4100000007bffb1f010000000c2272abe100000008ebab240100000009392338810000000646d30581000000098783a641000000062d005401000000085c47cde1000000057d55a00100000007518d69b100000004931cb0010000000660a5b701000000078c55bc0100000004e77d9d8100000004cdaaec0100000004931cb001000000036e558401000000052659a1c100000002beaad0010000000437d2e981000000020f001c01000000020f001c01000000015f556801000000015f556801000000000000000,0x20000000000001000800000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,21,85],⟨[0,1],[]⟩⟩,[(15669,.height 7),(43196,.vote 1 2),(5502,.vote 3 4),(17115,.vote 4 5),(396,.both 1 2),(2453,.successor 2),(5777,.both 3 4),(4115,.successor 4),(5777,.both 5 6)],0x10000000ede30ee310000000d88897d910000000cd74763810000000c25bc5a310000000c25b4dfd1000000095ffd32d100000008aeac72c100000007fd28af510000000a87c44cd100000008ae96a121000000074bc2036100000005e8ded9e1000000074babfd41000000069a4ccbb10000000485fb962100000003d495047100000005e8ded9e100000003232712a10000000a44f4ab9100000009697537e100000006f7caa2d1000000061c4ed201000000061c4ed2010000000380965e01000000049ee572f1000000037725b9110000000214511b510000000162dbe3a10000000162dbe3a1000000000000000,0x1020002004000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,21,87],⟨[0,1],[]⟩⟩,[(15121,.height 7),(45759,.vote 1 2),(5725,.vote 3 4),(16679,.vote 4 5),(2006,.successor 2),(5606,.both 3 4),(3600,.successor 4),(5502,.wait 5 6 5)],0x10000000e7c7af7c10000000d1fcfa7e10000000d1051e6b10000000bc76e4b410000000ba9ece1a10000000916b03ba10000000924b9c13100000007be4e45410000000a133f66a1000000086a87f8d100000006f4a55e4100000005b9cafb810000000712338ba10000000665fff94100000004616fb3e100000003b53b87c100000005b9ca4cc100000003090675010000000bf82cd421000000091aea406100000008273fade100000005e7fc412100000005e7fb66b100000003613b0601000000035ce418d100000001585b948100000001585ae5c1000000000000000,0x810000400800000000001000,6⟩,
  ⟨⟨[0,0,1,1,5,2,31],⟨[0],[1]⟩⟩,[(26570,.vote 0 1),(30937,.vote 1 2),(3076,.vote 2 3),(3042,.vote 3 4),(22363,.vote 4 5),(8374,.vote 5 6),(1446,.wait 5 6 5),(4191,.late 1 7)],0x10000000522a27381000000046e303d210000000432d2d98100000003e849fc410000000383c9478100000003f7cfa9410000000308000f4100000002f87a6241000000028c36d701000000025733c34100000001e32d61810000000208aac8410000000194a466810000000233dc03610000000225bedd010000000188ace701000000013a23ec0100000000eb9af10100000000eb9af101000000009d11f601000000005a807a81000000000000000,0x698c08001a60000016980000000000240000000000,6⟩,
  ⟨⟨[0,0,1,1,5,2,34],⟨[0],[1]⟩⟩,[(12527,.height 3),(26249,.vote 4 5),(616,.successor 1),(616,.successor 2),(4852,.gap 3 5),(16763,.both 4 5),(38377,.late 1 7)],0x10000001ed514d1310000002046605e710000001ce3e77de100000019a7333c4100000017b605520100000015c4c327e100000013d3953da100000011e25bdfd10000000ff12d5ea100000011e25ab1f10000000ff12c30c10000000a1d8af3f1000000082c5b44e10000001c4bbb14810000001b3b4906f100000018853bfbd1000000124a09a9f10000000f93fc53510000000f93fada010000000893f316010000000e6410c8e10000000cf2c8c54100000009b617765100000005d3a761f100000003e2705fe100000003e26f3201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,2,35],⟨[0],[1]⟩⟩,[(19580,.vote 4 5),(673,.successor 1),(673,.successor 2),(5169,.gap 3 5),(18308,.both 4 5),(13812,.late 1 4),(41785,.late 1 7)],0x100000021a925e841000000226a1423e10000001f8a0ba7810000001c0100286100000019e1e88e6100000017c2ea248100000015a3d28a810000001384cd7fc10000001165b88c810000001384d2cd410000001165bdda010000000b089ed14100000008e98f2b81000000232116a3610000001db49e04410000001abcb576c100000013f2334a4100000010fa4c102100000010fa52b1010000000956f4f6010000000e24531b010000000a9b3a5a21000000065d245641000000043e14b081000000043e19fe01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,2,39],⟨[0],[1]⟩⟩,[(2764,.vote 4 5),(19995,.gap 3 5),(18626,.both 4 5),(57246,.late 1 7),(1369,.slope 1 2)],0x100000023752d832100000024f2dbb4a100000021fcfbc3410000001efa53db310000001cbe4bbfb10000001921b2874100000017a980b2c1000000160a1c1fe100000013ce13efc1000000160a1bf6a100000013ce13c6810000000d19eb98a10000000adde33f4100000031dd6444c10000002abdba9c010000002099d571e10000001d99eba1710000001594b527110000001594b4f3810000000ccba474010000000b2c4ef89100000004781fab4100000004781f8201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,2,43],⟨[0],[1]⟩⟩,[(6867,.vote 4 5),(1114,.successor 1),(1114,.successor 2),(30302,.both 4 5),(60604,.late 1 7)],0x10000002af8638ee10000002b22f60f510000002800a7477100000023f2ba5d4100000020fb03f771000000265f3818c100000022dc4eea410000001f598ee7210000001bd6ab9a4100000015e77f808100000012efd4ddf1000000114e540a610000000dcb7c80c10000002fc7fadfe1000000296292ea61000000235e0027210000001f19dc4e6100000019b5b9d1f10000001451aedc010000000d8bc9e8010000000a886f16610000000705978cc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,2,47],⟨[0],[1]⟩⟩,[(5280,.vote 4 5),(30818,.both 4 5),(61636,.late 1 7),(2265,.slope 1 2)],0x10000002aa5a236210000002bef4b86b100000028bf4c59910000002587d50dc1000000225d7b839100000025e2d14f410000002374548fc100000020c50426e10000001d1283b9c100000016bdc6bc8100000013936b651100000011faf5d5a10000000e48739b410000003460f0dda10000002e000a2c2100000024596bc2e100000024098f4b710000001a76d6f11100000014aa42a4010000000dc6d718010000000765080f41000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated56 : group56.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group57 : List Query := [
  ⟨⟨[0,0,1,1,5,2,55],⟨[0],[1]⟩⟩,[(14389,.vote 4 5),(28537,.gap 3 5),(57074,.late 1 7)],0x1000000264566c40100000026088c76410000002314f38901000000217cb9eb810000001e4c46b081000000198399d8010000001653269d0100000015ce85fa010000001322b362010000001cb40d1301000000198399d8010000000ff24027010000000cc1ccec010000002f99e627410000002975d9ff0100000020f4a6b701000000198399d8010000001322b3620100000017eb603a810000000cc1ccec010000000660e67601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,2,63],⟨[0],[1]⟩⟩,[(11375,.height 0),(46283,.vote 4 5),(42342,.late 1 7)],0x100000025db50900100000025db5849c1000000211fe67e01000000211fe67e010000001c647c6c01000000211fe67e010000001c647c6c010000001c647c6c0100000017a9125a0100000017a9125a0100000012eda8480100000012eda848010000000e323e36010000001c648425c100000017a9125a0100000012eda8480100000012eda848010000000e323e36010000000e323e36010000000976d42401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,1],⟨[0],[]⟩⟩,[(9962,.height 6),(28346,.vote 1 2),(925,.vote 3 4),(26100,.vote 4 5),(20571,.vote 5 6),(279,.successor 2),(2561,.both 3 4),(5032,.both 4 5),(6225,.nested 5 6)],0x1000000097953f311000000086e398ca10000000795aefeb100000006eae44351000000065ba50e9100000007a7253a110000000596a49891000000051da41ce10000000483d007a1000000049bfbd43100000003ba5175a1000000030d223ac1000000025e24648100000003a800b7d1000000034074d0e1000000025f39d85100000001cffe154100000001cfee7b8100000000d5d53601000000054c29e511000000043e5a26b100000003938f6b51000000036f3ad19100000003e4e5c71100000002aa3a5b91000000023139dfe100000002025065a1000000021a7c323100000001a3bc6ea100000000f68d33c100000000b279f8810000000226b49bf100000001b109e45100000000ec096e51000000009d5c74a1000000009d4ff9a1000000000000000,0x21ad38060000003940001d531004003000400000,7⟩,
  ⟨⟨[0,0,1,1,5,3,2],⟨[0],[1]⟩⟩,[(22949,.vote 1 2),(1860,.vote 3 4),(28749,.vote 4 5),(25472,.vote 5 6),(230,.successor 2),(2113,.both 3 4),(4151,.both 4 5),(4891,.nested 5 6),(9586,.late 1 7)],0x100000009009eeb31000000082be25e11000000079dbedc110000000671a7afb1000000068501be71000000076c23663100000005b35e7c3100000004c3a4edf100000004ab48b0c100000004708d61b100000003e4137ee1000000030ada18f1000000029b1143e1000000037764dc0100000003368d5e0100000002511a038100000001f20fbc4100000001f20dee81000000010ca66a010000000372f58111000000036b25341100000002d8bb4b71000000020718093100000001855572c100000001447375e10000000081c46fe100000001c63ebb2100000001856447a100000000c2acf1810000000081cc93010000000081cb21a1000000000000000,0x6001aaa84000000200000000003ae62200e00000000e658880180006002000000,8⟩,
  ⟨⟨[0,0,1,1,5,3,3],⟨[0],[1]⟩⟩,[(24791,.vote 1 2),(760,.vote 3 4),(27420,.vote 4 5),(18496,.vote 5 6),(337,.successor 2),(3098,.both 3 4),(6085,.both 4 5),(7171,.nested 5 6),(11841,.late 1 7)],0x10000000ab9a4b93100000009444569b100000008f7c09b810000000723b25d91000000077f5d16d100000008a7f242c100000006a06272c10000000540f6c7b1000000055c8b45a100000005067b27210000000477d0c8110000000339590b5100000002d4c112a1000000047686e00100000003ec466ff100000002e6bfae31000000023bd7ea71000000023be5b1d1000000010b38340100000004cadfcb8100000003d81860d100000002f91dbcc1000000023ae2a9a100000001dbc4461100000000be50aaa1000000028fedcba100000001fc4eb641000000011d54123100000000be41546100000000be4c5a41000000000000000,0x6b5900000400001ecc40180003b400802000,8⟩,
  ⟨⟨[0,0,1,1,5,3,5],⟨[0],[1]⟩⟩,[(18877,.vote 1 2),(948,.vote 3 4),(30511,.vote 4 5),(17229,.vote 5 6),(1016,.both 1 2),(3319,.both 3 4),(6183,.both 4 5),(8655,.both 5 6),(13263,.late 1 7)],0x10000000b2895359100000009a8c34eb1000000093e8faf61000000093a304081000000083e36c1510000000908f818b100000006c76c42b100000006e3bcc2f100000005e7c3df61000000062bc3673100000004ebd6c251000000041ff714d10000000323ff688100000005001c37b1000000044e5d80c100000002ef9fbb510000000275e48de10000000275ee9db1000000012c127e610000000489e647010000000423f6070100000002c97c08a100000002638c644100000002a78bec1100000001fda886610000000131c8d8e100000000cbda6bc1000000022653f9a100000000cbd78cc100000000cbdf9961000000000000000,0x335840000001ccc018000ed00401000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated57 : group57.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group58 : List Query := [
  ⟨⟨[0,0,1,1,5,3,7],⟨[0],[1]⟩⟩,[(20943,.vote 1 2),(10946,.vote 3 4),(28282,.vote 4 5),(18222,.vote 5 6),(2037,.both 3 4),(3795,.both 4 5),(5312,.both 5 6),(10463,.late 1 7)],0x100000009948ed991000000091404779100000008a0eed5b1000000080a2ed49100000007e303d8c100000007fd81aab1000000061b5deeb1000000059263fd71000000052e94a4c100000005118c157100000004517edc410000000397b92c7100000002f74576e10000000441b0e0b100000003619044a100000002d6fd52410000000228c171c10000000228c2ae21000000013d15520100000002eeae90c1000000017754aec10000000138c98f41000000007d1ad2e100000001775e1821000000007d1f0901000000007d200621000000000000000,0x32206140000001c61c0060000e218004004000,8⟩,
  ⟨⟨[0,0,1,1,5,3,9],⟨[0],[1]⟩⟩,[(11002,.vote 1 2),(30327,.vote 2 3),(19418,.vote 3 4),(14921,.vote 4 5),(4116,.vote 5 6),(619,.both 1 2),(644,.nested 2 3),(538,.successor 3),(3157,.both 4 5),(5881,.both 5 6),(9376,.late 1 7)],0x10000000b5c9a10c1000000095902f1b10000000916e62701000000077088339100000006d135386100000007a0eb927100000005ae52ae01000000054d6a8771000000048b7c55810000000368994c9100000002a6aff1110000000307aaf2d10000000245bfbc01000000048b8141810000000307b185a1000000028663dde100000001e4d240710000000122e3305100000000c1ef44a1000000048b55999100000003078d3dd100000002a6a517410000000245ae87a10000000122d4c74100000000c1e132c10000000122da3ef100000000c1ec2221000000000000000,0x7e1000001d3190298000,7⟩,
  ⟨⟨[0,0,1,1,5,3,11],⟨[0],[1]⟩⟩,[(12307,.vote 1 2),(32787,.vote 2 3),(20629,.vote 3 4),(14267,.vote 4 5),(4523,.vote 5 6),(154,.nested 2 3),(116,.successor 3),(2617,.both 4 5),(4876,.both 5 6),(7723,.late 1 7)],0x1000000097be8e841000000080b39069100000007b927d74100000005f81bfb9100000005d6e35c2100000006ac1485e100000004edca08e100000004355d1ef100000003f4a1156100000002bbddedd1000000023aa07ee1000000027714d651000000020253972100000003cc7e7f51000000028b004051000000022fe2fc8100000001a5e912a100000000f91eccc100000000b0c6ad81000000028312a9a100000001e24d0ce100000000a0c63c2100000000f123135100000000a0c094a1000000000000000,0xf8c100000ecc0d301a600000,7⟩,
  ⟨⟨[0,0,1,1,5,3,13],⟨[0],[1]⟩⟩,[(19605,.vote 1 2),(8771,.vote 3 4),(35672,.vote 4 5),(18615,.vote 5 6),(446,.both 1 2),(2274,.both 4 5),(4237,.both 5 6),(10380,.late 1 7)],0x10000000a88f2b1c1000000098d08d311000000091f011b21000000096c857ee1000000086df7a101000000095e19eda1000000070866c42100000006f59cfee100000005f712636100000004f8ffbe810000000403614cf1000000046ce2afc1000000036e5b56a10000000441758d310000000375601cb10000000347bc6901000000027c428a7100000002182aee91000000017153292100000001e8f9eef100000001a318e80100000000d192c8f1000000008bb50461000000008baedf41000000000000000,0xca6400000001d300009000d300000010000,7⟩,
  ⟨⟨[0,0,1,1,5,3,15],⟨[0],[1]⟩⟩,[(21062,.vote 1 2),(6563,.vote 3 4),(37162,.vote 4 5),(20249,.vote 5 6),(1544,.both 4 5),(2877,.both 5 6),(10541,.late 1 7)],0x10000000b1f75fb2100000009f750141100000009750ee601000000096aa0988100000008977b979100000009ed3b69a10000000792123ba10000000737db70c100000006647da4a100000005a55f28a100000004ad431eb100000004d633e5c100000003e424a261000000048788b9510000000384f61711000000037e77ba1100000002805247210000000297db369100000001c2a32d21000000011c941d41000000005ede4821000000005ed78d01000000000000000,0x369900000000034c0002400001a60000000000000018000,7⟩,
  ⟨⟨[0,0,1,1,5,3,21],⟨[0],[1]⟩⟩,[(14875,.vote 1 2),(10727,.vote 2 3),(14520,.vote 3 4),(32454,.vote 4 5),(12997,.vote 5 6),(190,.both 1 2),(190,.successor 2),(2772,.both 3 4),(2772,.both 5 6),(8505,.late 1 7)],0x10000000aa27ed7c100000008fd5fdd8100000008a3b50bc1000000077993ae1100000006a4ee840100000006a4f0fdc100000005506d2a41000000057acd265100000004a62b40810000000632b3b22100000004faf0e9810000000450ae35410000000351adf58100000003fd0f2c0100000002a88e9cc100000001a9303f4100000001541151c1000000027d7874c10000000153b3fe81000000023797b6a100000001a9aeed4100000000ff6c390100000000aa45f88100000000aa45f881000000000000000,0xa2441000000c941000000000200000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated58 : group58.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,5,2,31,35,0,0,0,0,0] [0,0,1,1,5,3,21,87,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.join (Vetted.all validated4) (Vetted.all validated5))) (Vetted.join (Vetted.join (Vetted.all validated6) (Vetted.all validated7)) (Vetted.join (Vetted.all validated8) (Vetted.all validated9)))) (Vetted.join (Vetted.join (Vetted.all validated10) (Vetted.join (Vetted.all validated11) (Vetted.all validated12))) (Vetted.join (Vetted.join (Vetted.all validated13) (Vetted.all validated14)) (Vetted.join (Vetted.all validated15) (Vetted.all validated16))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated17) (Vetted.join (Vetted.all validated18) (Vetted.all validated19))) (Vetted.join (Vetted.join (Vetted.all validated20) (Vetted.all validated21)) (Vetted.join (Vetted.all validated22) (Vetted.all validated23)))) (Vetted.join (Vetted.join (Vetted.all validated24) (Vetted.join (Vetted.all validated25) (Vetted.all validated26))) (Vetted.join (Vetted.join (Vetted.all validated27) (Vetted.all validated28)) (Vetted.join (Vetted.all validated29) (Vetted.all validated30)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated31) (Vetted.join (Vetted.all validated32) (Vetted.all validated33))) (Vetted.join (Vetted.join (Vetted.all validated34) (Vetted.all validated35)) (Vetted.join (Vetted.all validated36) (Vetted.all validated37)))) (Vetted.join (Vetted.join (Vetted.all validated38) (Vetted.join (Vetted.all validated39) (Vetted.all validated40))) (Vetted.join (Vetted.join (Vetted.all validated41) (Vetted.all validated42)) (Vetted.join (Vetted.all validated43) (Vetted.all validated44))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated45) (Vetted.join (Vetted.all validated46) (Vetted.all validated47))) (Vetted.join (Vetted.join (Vetted.all validated48) (Vetted.all validated49)) (Vetted.join (Vetted.all validated50) (Vetted.all validated51)))) (Vetted.join (Vetted.join (Vetted.all validated52) (Vetted.join (Vetted.all validated53) (Vetted.all validated54))) (Vetted.join (Vetted.join (Vetted.all validated55) (Vetted.all validated56)) (Vetted.join (Vetted.all validated57) (Vetted.all validated58)))))))
  exact ⟨tree2,pathCheck2,v⟩

open Balance Cover Insert Tercio
open Balance
theorem crown_formula (d : List ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => List ℕ) d (fun _ v => v ++ [2^v.length-1]) n = raiseBy n d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change crown _ = crown (raiseBy n d)
    exact congrArg crown ih
set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H2_R1_H3_R1.H1 := by
  intro tables d s pre c a b3 v low high
  have bounds : Rank.Inputs := by
    intro w t q n
    obtain ⟨x,y⟩ := raise_rare t q 100
    have h := tables (raiseBy 100 w) (orders (raiseBy 100 w))
      ⟨x.earlier,x.transitive,nodup_orders _,fun _ => mem_orders,y⟩
      (by rw [raiseBy_length];omega) ⟨raiseBy 99 w,rfl⟩
    exact (Averages.translate (List.Perm.refl (orders (raiseBy 100 w)))).mp h
  obtain ⟨t,u,nd,all,rare⟩ := pre
  have perm : s.Perm (orders d) :=
    Insert.same nd (nodup_orders d) fun w => (all w).trans mem_orders.symm
  have q : Gap.Rare d := by
    intro x y g h
    rw [← perm.countP_eq,← perm.length_eq]
    exact rare x y g h
  have top : Topological d := ⟨t,u⟩
  obtain ⟨z,g⟩ := raise_rare top q 100
  have long : 13 ≤ (raiseBy 100 d).length := by rw [raiseBy_length]; omega
  have size : 4 ≤ d.length := by obtain ⟨_,_,i,_,j,_⟩ := b3; omega
  obtain ⟨e,f⟩ := Slots.sufficient (Rank.sufficient bounds) d top q size
  refine Parts.clear path0 path1 path2 z long (raiseBy_cross a 100)
    (Gap.unique z (raiseBy_cross b3 100) g e) (f.suffice g) ?_
  rw [← crown_formula]
  exact ⟨Or.inr low,Or.inr high⟩
