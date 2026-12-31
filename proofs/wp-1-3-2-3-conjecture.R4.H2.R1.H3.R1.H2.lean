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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,5,3,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,29],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,35],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,43],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,3,63],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,1,5,5],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,1,5,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,3],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,5,3,21,87,0,0,0,0,0] [0,0,1,1,5,7,3,0,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,5,3,21],⟨[],[0]⟩⟩,[(7902,.height 6),(13118,.height 7),(46471,.vote 2 3),(19258,.vote 5 6),(2144,.successor 3),(7361,.both 4 5),(3747,.successor 5)],0x10000001298f1d79100000010804dc1d10000000fb8b293410000000dac2145110000000c49b59a010000000b67a1a0010000000c86fa92d100000008feb950d1000000081cace8a1000000073a98eea10000000a1fee8c810000000870ca5b71000000066145ad0100000004d3761381000000073a833471000000061b29c40100000003b24174d100000002d0350ca100000004d376b081000000021836820100000005e3309471000000046a647f0100000002a63bee0100000001c427f40100000001c42871a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,23],⟨[],[0]⟩⟩,[(16122,.height 7),(43157,.vote 2 3),(1307,.vote 4 5),(21546,.vote 5 6),(45,.vote 6 7),(2139,.successor 3),(5978,.both 4 5),(3839,.successor 5),(5867,.wait 6 7 6)],0x10000000eacfdf9210000000d20def0010000000c9f7358b10000000b2bb5a1710000000b08e65491000000096427cbc100000009ee926ae1000000072fbba8e10000000708631f8100000005c0946361000000084baafd7100000006763b90c100000004e78441f10000000397d7939100000005bc989061000000050510cac100000002de438e210000000226b62c410000000395ea42d1000000016f20600100000003960283e1000000016f33c741000000016f34a241000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,29],⟨[],[0]⟩⟩,[(10300,.height 6),(10300,.height 7),(48721,.vote 2 3),(30680,.vote 5 6)],0x100000014b8562801000000126af74001000000101d9858010000000dd03970010000000ca989fc010000000b82da8801000000101d9858010000000b82da88010000000a5c2b140100000009357ba00100000009f9f0980100000007ac91b00100000007ac91b00100000005c16d440100000005c16d4401000000049abdd001000000049abdd00100000003740e5c0100000003740e5c01000000024d5ee80100000003740e5c01000000024d5ee801000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,5,3,31],⟨[],[0]⟩⟩,[(16110,.height 7),(43105,.vote 2 3),(30745,.vote 5 6),(2346,.vote 6 7),(7694,.wait 6 7 6)],0x10000001164c973810000000fa23338a10000000dcaf71f810000000c12b3d3c10000000bd4c239010000000a3124cb810000000dcaf71f810000000a3124cb8100000009fd861fe1000000084f95c341000000084dbb3c4100000006885176c100000006d0d6cd6100000005189381a100000004b3eb200100000003c322800100000003c322800100000002d259e00100000002d259e00100000001e191400100000001e18cd081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,35],⟨[],[0]⟩⟩,[(21861,.height 4),(2045,.height 5),(40272,.height 7),(15304,.vote 5 6),(702,.successor 2),(702,.successor 3),(19114,.both 5 6)],0x10000002d0ffd43a100000025e3d78da10000002a4e55302100000023728c52410000001f6009bb710000001ceeb80ff10000001a7d1a9541000000180bc8e9c1000000159a42da610000001328eabec1000000159a35fa210000001307f87ea10000000bd479a421000000096314a8410000002004d01fa10000001c29569a610000001537a60b21000000115c294dd1000000115c193581000000090061e0010000001049b039810000000c374dd35100000007545ead2100000004e2f25e4100000004e2e57e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,39],⟨[],[0]⟩⟩,[(22790,.height 4),(42459,.height 7),(11961,.vote 5 6),(21230,.both 5 6),(1560,.slope 2 3)],0x10000002d28f8f8e100000025de2f05e10000002b22ea8f6100000024316723c100000020c2edd6d10000001e36fa15510000001a192b77c1000000186c609e410000001692d7e6210000001406e12d410000001692d1f76100000013e91ee0e10000000c62c4d56100000009d6c82dc10000002635c6e5310000001d847b952100000018d3402591000000123b0049f1000000123af8df81000000097d8602010000000cbc2a2471000000051813d2c100000005180de401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,43],⟨[],[0]⟩⟩,[(7851,.height 5),(62706,.height 7),(1008,.successor 2),(1008,.successor 3),(27427,.both 5 6)],0x1000000386e562fb1000000308baf48b1000000346ac416610000002cfb7796d1000000286f59e92100000024df230fd10000002b818e20e10000002773496251000000236538c1510000001ef8e5bc010000001836b28c4100000014a67d6411000000132c9164710000000f1e629ee10000002d5b00257100000025dc904a51000000224ad115710000001ba8738a9100000015061962010000000e0410ec010000000c2a72f571000000081c4b82e1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,3,47],⟨[],[0]⟩⟩,[(9656,.height 5),(62248,.height 7),(1800,.both 2 3),(26296,.both 5 6)],0x1000000396f4ab48100000031661a14810000003539100cc10000002d9e73f0c100000029bc59fe8100000025f4b083c10000002c41de608100000028060ad60100000024981e4a810000001fdb53e80100000018cccfb68100000015051f8dc100000013a89402810000000f6cb6730100000030d16599810000002635bff081000000265cdaad410000001bfa0d85c100000014dec9e8010000000de9dbf0010000000877c87b01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,3,55],⟨[],[0]⟩⟩,[(3840,.height 4),(65387,.height 7),(30773,.gap 4 6)],0x100000034270f18010000002c6a756701000000316e37fb0100000029b19e4a010000002766ab8001000000241b17b0810000001cf14205010000001a386ae80100000017ed781e0100000014a1e44e810000002262e199010000001e5fe8530100000012e9ae37010000000f0b5db5010000003040006d4100000026663a16010000001d3af2c40100000015ec3613010000001bf08eb0010000000e9d79620100000007bc925e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,3,63],⟨[],[0]⟩⟩,[(61725,.height 7),(38275,.vote 5 6)],0x10000003e15b29f0100000036b4598681000000372fbb38010000003049c3d1010000002daadae30100000028e86ab8810000002fce621f810000002963cc6a0100000026c4e37c010000002202735181000000227dd503010000001b97dd9c010000001b97dd9c0100000014b1e63501000000227dd503010000001b97dd9c010000001b97dd9c0100000014b1e6350100000014b1e635010000000dcbeece01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,5,5],⟨[],[0]⟩⟩,[(23955,.height 6),(29540,.vote 2 3),(14961,.vote 5 6),(8409,.both 2 3),(1271,.successor 3),(8409,.both 4 5),(13454,.nested 5 6)],0x100000010830788510000000e79b766f10000000be5b99f110000000a70ae08b10000000fb1e10d510000000a8e911c510000000a70ae08b10000000667abfd710000000a8e911c51000000066d8557a10000000992e7e6e10000000574c17c410000000574c17c410000000258df3e0100000009145a9251000000050b4bb5d1000000050b4bb5d100000002048105a1000000050b54dd9100000002048858a100000002048858a1000000000000000,0x8042000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,5,7,0],⟨[],[0]⟩⟩,[(13505,.height 4),(33634,.height 7),(19306,.vote 6 7),(845,.wait 2 3 2),(12581,.both 5 6),(20129,.nested 6 7)],0x100000026d9b0209100000020dddd6f61000000215bbb96f10000001b9f46e8310000001babaf716100000016a3c60ca10000001754c44f810000001304d87451000000131e2feb910000000f17dbc5b1000000131e2076610000000f17cee4010000000c13051711000000090e48c3a10000000d957da031000000078bf4c0a1000000078be7df010000000304c32601000000187ee88d71000000142a63f4510000001548aefef1000000110e9be331000000109a2bf3110000000d957c9aa10000000cc4194a8100000009f68f02510000000a0fe67991000000078bf3e6b10000000a0fd70461000000078be7050100000004871d38110000000304c277a1000000078bf4c0a10000000304cd74210000000304c32601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,7,0],⟨[0],[]⟩⟩,[(19774,.height 6),(21357,.vote 1 2),(2393,.vote 4 5),(21343,.vote 5 6),(4678,.both 1 2),(5968,.both 3 4),(11119,.both 4 5),(13367,.nested 5 6)],0x10000000fc44222410000000e304b63f10000000c372c56910000000ea5cec9b10000000b243e32610000000c4394eb31000000084707f1310000000a6f039571000000078fbefb910000000a2a874fe10000000729082f9100000006ab08b3b1000000044bd590e10000000671b65f910000000394856a71000000039480e701000000016e9c8a010000000af33f40f1000000095281b541000000081a30ebd100000006d860237100000009a2aae6b100000006d8689461000000068922c33100000003fb32533100000006232df77100000003fb37a29100000005deb1b1e1000000039480d6910000000316815ab1000000016e9c7ce100000003947ef871000000016e9afe61000000016e976201000000000000000,0x500000000,4⟩,
  ⟨⟨[0,0,1,1,5,7,1],⟨[],[0]⟩⟩,[(6916,.height 4),(29790,.height 7),(20420,.vote 6 7),(10000,.both 2 3),(3819,.gap 4 6),(10000,.both 5 6),(19055,.nested 6 7)],0x10000001d5be3b0210000001a64d4d721000000162a5f8aa100000013cba100e100000018f9a3d9c100000011fef0d4c1000000135ea9d8c10000000d3269f66100000011cdde93410000000bff4a4e2100000011cdde93410000000bff4a4e210000000bd53ac9c10000000732c544810000000acc2d650100000005ffa7710100000005ffa77101000000026642fa010000000f98a772210000000acc2352e10000001093b96ec10000000acc27e6c10000000acc2352e100000005ffa108610000000a9b15a54100000005ffa2dd210000000a9b15a54100000005ffa2dd2100000005d59358c100000002663f508100000005ffa77101000000026642fa01000000026642fa01000000000000000,0x60,3⟩,
  ⟨⟨[0,0,1,1,5,7,2],⟨[],[0]⟩⟩,[(20044,.height 7),(18788,.vote 2 3),(14176,.vote 5 6),(16123,.vote 6 7),(6050,.both 4 5),(11271,.both 5 6),(13549,.nested 6 7)],0x10000001398dd0261000000111cf0591100000011055c13710000000e73b55f510000000b6f45c2c10000000c56b84d810000000d8b93b3210000000a6ad577210000000846d7421100000008b5ad526100000008182b762100000007421dad2100000004dd403171000000045add4ce100000006884e25d100000003a10d67c100000003a1180d910000000173a59a010000000a7cf2de7100000008a51ef7510000000741f4b281000000055611dc21000000045abc846100000003a0ffac2100000001739218e100000003a107745100000001739852a10000000173a0d741000000000000000,0xa4000,4⟩,
  ⟨⟨[0,0,1,1,5,7,3],⟨[],[0]⟩⟩,[(19227,.height 7),(17246,.vote 2 3),(15430,.vote 5 6),(13937,.vote 6 7),(4548,.both 2 3),(5803,.both 4 5),(10812,.both 5 6),(12997,.nested 6 7)],0x10000001166cccd710000000f6cd011410000000df4d447a10000000cc3968b910000000db250ea510000000bd5efd3110000000c33698131000000090d0794310000000a1f2f21e1000000085aca456100000009098a801100000006f64e7e1100000005c1d00e01000000042d63a701000000064426dbe1000000037b391f31000000037b2ca25100000001647bc40100000006f63ffe1100000006f63ea511000000042d566631000000042d56f961000000037b19141100000001646c1f01000000037b30579100000001647ebb61000000016474bde1000000000000000,0x400000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,5,3,21,87,0,0,0,0,0] [0,0,1,1,5,7,3,0,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,5,3,21,87,0,0,0,0,0] [0,0,1,1,5,7,3,0,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,5,3,21,87,0,0,0,0,0] [0,0,1,1,5,7,3,0,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,5,3,21,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,93],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,21,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,3,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,29],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,3,29,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,29],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,93],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,3,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,21],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,29],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,3,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,3,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,5,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,9],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,5,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,53],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,61],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,11,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,5,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,21],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,5,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,53],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,61],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,5,29,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,53],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,61],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,93],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,125],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,29,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,5,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,53],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,61],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,5,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,53],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,61],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,5,63],false⟩ [⟨[0,1],[]⟩]],.split [.split [.leaf ⟨[0,0,1,1,5,7,2,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,66],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,2,127],false⟩ [⟨[0,1],[]⟩]],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,5,3,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,23],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,5,3,29,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,3,29,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,43],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,93],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,29,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,5,3,31,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,3,31,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,43],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,31,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,5,3,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,43],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,3,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,5,5,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,5,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,37],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,45],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,53],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,61],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,5,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,7,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,3],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,5,3,21,87,0,0,0,0,0] [0,0,1,1,5,7,3,0,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,5,3,21,87],⟨[0,1],[]⟩⟩,[(15121,.height 7),(45759,.vote 1 2),(5725,.vote 3 4),(16679,.vote 4 5),(2006,.successor 2),(5606,.both 3 4),(3600,.successor 4),(5502,.wait 5 6 5)],0x10000000e7c7af7c10000000d1fcfa7e10000000d1051e6b10000000bc76e4b410000000ba9ece1a10000000916b03ba10000000924b9c13100000007be4e45410000000a133f66a1000000086a87f8d100000006f4a55e4100000005b9cafb810000000712338ba10000000665fff94100000004616fb3e100000003b53b87c100000005b9ca4cc100000003090675010000000bf82cd421000000091aea406100000008273fade100000005e7fc412100000005e7fb66b100000003613b0601000000035ce418d100000001585b948100000001585ae5c1000000000000000,0x810000400800000000001000,6⟩,
  ⟨⟨[0,0,1,1,5,3,21,93],⟨[0,1],[]⟩⟩,[(14713,.height 7),(42949,.vote 1 2),(16092,.vote 3 4),(17680,.vote 4 5),(487,.both 1 2),(475,.successor 2),(499,.successor 4),(7107,.both 5 6)],0x10000000fe8a0c1010000000e6f2d80210000000d9500ed610000000cbaa098f10000000e6f33cca10000000b060aa9e10000000a2bd4c80100000009517ac01100000009b6ccc9b100000008023838510000000877309b0100000006bd67b10100000006c2ad4a3100000005e8678571000000050e18b8d10000000433cff17100000004991bae9100000003597f7fe10000000a0c8e3ee1000000089649ea51000000078d52bb31000000063e0ce99100000004eed3b1010000000349e27601000000028edbb3d100000001b48e44e1000000000000000,0x8000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,21,95],⟨[0,1],[]⟩⟩,[(14374,.height 7),(44965,.vote 1 2),(16347,.vote 3 4),(17449,.vote 4 5),(6865,.wait 5 6 5)],0x10000000fba8f88010000000e31bd8be10000000db6eddaa10000000c8412e4010000000e0ce4e0210000000ad6683c210000000a807136a10000000928bd944100000009661aac6100000007dd48b041000000082d10bbe1000000069e1a05a100000006a43fac0100000005cd6a1d0100000004f6948e01000000041fbeff010000000481f360810000000348e970010000000abdcce061000000086863cca1000000086a6b4a51000000061d308b3100000004d1baf60100000003367ca40100000001adaa31c1000000000000000,0x10000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,21,119],⟨[0,1],[]⟩⟩,[(15167,.height 7),(54719,.vote 1 2),(548,.vote 3 4),(11886,.vote 4 5),(3163,.successor 2),(8840,.both 3 4),(5677,.successor 4)],0x10000000de31b46810000000c9e4231010000000c53ecfe010000000b1e899f810000000a7f40540100000008603aa8010000000815da9e010000000750bd3d810000000ad06ce501000000096fb443810000000692655c010000000531acba810000000a2e06b981000000091e94260100000005efff308100000004e081c60100000007ea9ca58100000003d0f419010000000bc36fc881000000096597b08100000006c7b9b4010000000515cb470100000006e39664c10000000363dcda01000000021f01dd01000000000000000,0x80000000080,6⟩,
  ⟨⟨[0,0,1,1,5,3,21,127],⟨[0,1],[]⟩⟩,[(17132,.height 7),(58193,.vote 1 2),(24022,.vote 3 4),(653,.vote 4 5)],0x1000000114e095b010000000f63e2d7010000000f5a8b7b810000000d79bc53010000000f6d3a32810000000b98ed2a810000000b863e738100000009a56f4b010000000b7ce718010000000992c094010000000992c0940100000007a89a10010000000d670d9c010000000b7ce718010000000992c0940100000007a89a100100000007a89a100100000005be738c010000000992c0940100000007a89a100100000007a89a100100000005be738c0100000005be738c0100000003d44d0801000000000000000,0x800080000000400002,5⟩,
  ⟨⟨[0,0,1,1,5,3,23,2],⟨[0,1],[]⟩⟩,[(6753,.height 7),(28951,.vote 1 2),(4024,.vote 3 4),(25186,.vote 4 5),(10067,.vote 5 6),(14278,.vote 6 7),(748,.successor 2),(2090,.both 3 4),(1342,.successor 4),(2051,.wait 5 6 5),(4509,.nested 6 7)],0x100000007fa652aa100000007383d2da10000000662ed30a10000000684e4468100000006799957810000000543faa58100000004acf2ae21000000048367314100000004d681aaa100000004433e7fa10000000377599fe100000003024b904100000004030f54e10000000382a545810000000281eaad2100000002018641810000000281eeafb100000001812a4b810000000241b9ec410000000140f673910000000140faaf51000000008067180100000005053acb810000000483465a810000000402e0ce8100000003022ab9810000000281cad1410000000281d5aba10000000181164841000000020172f4e100000001c13c71810000000100b5652100000000c08485810000000140ecf3b100000000805c1b810000000140ef66e100000000805e11410000000080617441000000000000000,0x3000803904100000000000c00060600000000000381001c0700200020000020000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,5,3,23,3],⟨[0,1],[]⟩⟩,[(6706,.height 7),(30347,.vote 1 2),(3567,.vote 3 4),(26001,.vote 4 5),(10118,.vote 5 6),(12596,.vote 6 7),(743,.successor 2),(2075,.both 3 4),(1333,.successor 4),(2037,.wait 5 6 5),(4478,.nested 6 7)],0x1000000079fd0c181000000071f12615100000006578185810000000672f71611000000066e199a51000000053a98e65100000004a49261c1000000047b56126100000004cdc1dbd1000000043b8a2a41000000037118d1e100000002fcdeb2c100000003fbe9afd1000000037c5e9821000000027d7358f100000001fdef6561000000027d5d8311000000017e6ed501000000023da812f1000000013eb916f1000000013eaeded1000000007f7cb801000000047b5f09f100000003fbd36de100000002fce7aa51000000027d633261000000027d55a641000000017e688ac100000001fdf6cfd100000001be2a142100000000fefd30f100000000bf379961000000013ea5b711000000007f756501000000013eb029c1000000007f7dc0c1000000007f7593e1000000000000000,0x30010039040800000000000e200c0600000000007038a01c01e0000c00006000000,8⟩,
  ⟨⟨[0,0,1,1,5,3,23,5],⟨[0,1],[]⟩⟩,[(13579,.height 7),(40573,.vote 1 2),(3880,.vote 3 4),(9955,.vote 4 5),(12137,.vote 6 7),(4377,.both 3 4),(2136,.successor 4),(2951,.both 5 6),(8880,.nested 6 7),(1531,.slope 5 6)],0x10000000ba3a828f10000000a2e9179f10000000c150bd6410000000a56e9c83100000009154b7ff10000000706c093f100000007ffcc91b1000000067f1b1291000000094f41aaa100000007730b4491000000064d5d739100000004d2dfdff1000000064fa627a1000000075a198b910000000434b4c70100000004337f085100000005405ddc810000000326a1896100000004b9ebec0100000002a030a93100000002a02d3341000000010ce10201000000076ce93721000000067f1172610000000452b969e10000000358786bc100000005a22e23a1000000044c683e910000000326ba6d910000000232ad5af100000003ad06049100000001934c835100000002a02b5781000000010cdf856100000002a02b5781000000010cdf8561000000010cdcc0a1000000000000000,0x500004000802006002c0100,6⟩,
  ⟨⟨[0,0,1,1,5,3,23,7],⟨[0,1],[]⟩⟩,[(6757,.height 7),(30066,.vote 1 2),(4052,.vote 3 4),(28897,.vote 4 5),(10799,.vote 5 6),(9536,.vote 6 7),(2198,.both 3 4),(1099,.successor 4),(2198,.both 5 6),(4397,.nested 6 7)],0x1000000075031644100000006981e250100000006c4801e0100000006db9aec010000000607dbe1810000000502fda78100000004f07cfe8100000004bf7301410000000514842ec1000000047be4b18100000003a37da2c1000000032a4eda41000000032a60630100000003b15f0be1000000021c43a941000000021c3ae4e100000002a33a14c100000001952ab341000000025f9ac34100000001519198b100000001519198b100000000870a50010000000438675c0100000002a349c14100000002a340998100000001952fea4100000001d8baf3e100000000caa11ce10000000151a04cc100000000871613410000000151896961000000008703c3c1000000008703c3c1000000000000000,0x20100062220c04000000650180c0000000e188180e50c0c1080030010200000310081000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,23,9],⟨[0,1],[]⟩⟩,[(1737,.height 5),(1737,.height 6),(1737,.height 7),(16798,.vote 1 2),(26359,.vote 2 3),(22932,.vote 3 4),(17209,.vote 4 5),(5538,.vote 5 6),(5952,.vote 6 7)],0x10000000667f78b0100000005d2e10a01000000053dca890100000004a8b40801000000053dca890100000004139d870100000004139d8701000000037e870601000000031b22b00100000002860c2f0100000002e970850100000002545a0401000000031b22b00100000002545a040100000001f0f5ae01000000018d915801000000015bdf2d01000000012a2d0201000000014b4e740100000000f87ad70100000000951681010000000063645601000000031b22b00100000002545a040100000002545a040100000001f0f5ae01000000018d915801000000012a2d020100000000c6c8ac01000000009516810100000000636456010000000063645601000000000000000,0x2000c040202008000000c101810000006032381818080180000001800800002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,5,3,23,11],⟨[0,1],[]⟩⟩,[(1228,.height 5),(1228,.height 6),(1555,.height 7),(16479,.vote 1 2),(24792,.vote 2 3),(22148,.vote 3 4),(18177,.vote 4 5),(7345,.vote 5 6),(7047,.vote 6 7)],0x1000000050105e501000000048e447401000000041b83030100000003a8c19201000000041b8303010000000336002101000000033600210100000002c33eb001000000027cfa6801000000020a38f70100000002507d3f0100000001ddbbce010000000286556d0100000001e716d30100000001977786010000000147d839010000000124b6150100000000f838ec01000000010c86ad0100000000c70e40810000000085777b010000000058fa520100000001a599b001000000015f55680100000000d2ccd801000000008c8890010000000069666c0100000000464448010000000046444801000000000000000,0x4004190001000402091210000080000000302803801802010000000603103988c2700c188331308800023020300000000604060200000000002,9⟩,
  ⟨⟨[0,0,1,1,5,3,23,13],⟨[0,1],[]⟩⟩,[(1102,.height 5),(1102,.height 6),(2375,.height 7),(18741,.vote 1 2),(11206,.vote 2 3),(18053,.vote 3 4),(24790,.vote 4 5),(10830,.vote 5 6),(11802,.vote 6 7)],0x100000005e9e909010000000566e7700100000004e3e5d7010000000460e43e0100000004e3e5d70100000003dde2a50100000003dde2a501000000035ae10c01000000031bd278010000000298d0df0100000002d7df73010000000254ddda0100000003403e330100000002794995010000000215cf460100000001b254f7010000000192cdad01000000014edaa8010000000157bb9b0100000000f8b1c58100000000cbd90f010000000087e60a01000000017a577801000000013b48e40100000000fc3a500100000000bd2bbc01000000005e95de01000000003f0e9401000000003f0e9401000000000000000,0x802801cb00000739460000000000000000c340079003c40020000100000c188039c470473887003811804000c1000e006000000030c001c00e0000000000002,9⟩,
  ⟨⟨[0,0,1,1,5,3,23,15],⟨[0,1],[]⟩⟩,[(682,.height 5),(682,.height 6),(2704,.height 7),(18700,.vote 1 2),(11115,.vote 2 3),(17642,.vote 3 4),(23992,.vote 4 5),(11668,.vote 5 6),(12815,.vote 6 7)],0x10000000573f3480100000004ff905c01000000048b2d70010000000416ca8401000000048b2d700100000003a267980100000003a2679801000000032e04ac010000000306fe700100000002929b840100000002b9a1c00100000002453ed4010000000340d80201000000027f186601000000021e38980100000001bd58ca0100000001a9d5ac01000000015c78fc010000000149a5a60100000000e8c5d80100000000e8161001000000009ab9600100000000c31f2c01000000007512b401000000003a895a010000000027063c010000000027063c01000000000000000,0xde82204046580200d3328600300044000010000000000001df61a00e79a21cf30062000008800003bf60e24076e7c4a70176e7c4a38023802e90004003b9860047004700000000001ef30c00c72011c008800001000000002,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,5,3,23,21],⟨[0,1],[]⟩⟩,[(6273,.height 7),(19725,.vote 1 2),(25913,.vote 2 3),(27473,.vote 3 4),(6395,.vote 4 5),(8007,.vote 6 7),(1726,.both 3 4),(1726,.both 5 6),(2762,.nested 6 7)],0x100000006ff3c3331000000065305b0f1000000057754a61100000004dd8f697100000004e71c7c3100000003e2ee0a310000000401de5e910000000360d6d131000000051dc1a4610000000437d7cfe100000003bf4f7e6100000002ff579ca1000000042931cfe1000000031dc10d210000000258227041000000020b0df9a100000002ff579ca100000001fbda2bc1000000026b6a8d41000000017fa73a71000000017fa73a7100000000c8e6aa01000000025e9a516100000001dd23d1e100000001649b8061000000010916f3a1000000010916f3a1000000006a0cd7c100000001090dcbe1000000006a0584c1000000006a0584c1000000000000000,0xc4c002287843400000000060c0000080c5878c30000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,23,23],⟨[0,1],[]⟩⟩,[(5676,.height 7),(20037,.vote 1 2),(25750,.vote 2 3),(28796,.vote 3 4),(4722,.vote 4 5),(540,.vote 5 6),(10714,.vote 6 7),(1046,.both 3 4),(1046,.both 5 6),(1673,.nested 6 7)],0x10000000695f25a8100000005f7f44641000000053733ca2100000004aa5f5ec100000004e5c9ad8100000003dcdb698100000003e99ee2a1000000035864478100000004876ac94100000003d543d5e1000000038668fa4100000002f46240c10000000468388da1000000035ae419e100000002ad805e81000000024929766100000002cb123681000000020a50db4100000002062fbae100000001658e998100000001658e998100000000e50db20100000001383e2c2100000000b7c003c100000000a09365c1000000004035774100000000a0a1216100000000404073c100000000404073c1000000000000000,0x626003161e118c0000000000183000004220031623c62e030000001000000400002,7⟩,
  ⟨⟨[0,0,1,1,5,3,23,29],⟨[0,1],[2]⟩⟩,[(36172,.vote 1 2),(15727,.vote 2 3),(19610,.vote 3 4),(11507,.vote 4 5),(5888,.vote 6 7),(2724,.both 5 6),(5448,.late 2 7),(2924,.late 2 8)],0x1000000094697bfe1000000085ccbcd21000000062c377b6100000006724a42a100000006db65e5e1000000057d097d6100000004cddb12e10000000487c8b82100000003fba13c41000000039840024100000003a7f93841000000034497fe4100000005182cc14100000003d4fe614100000003336731410000000291d0014100000002499b3e8100000001f5f33a81000000022dba23c100000001a24bff2100000000faf80c0100000000a750080100000001b209204100000001a24fea4100000000a7532a8100000000a7532a81000000000000000,0x10088200000480200900804002,6⟩,
  ⟨⟨[0,0,1,1,5,3,23,29],⟨[0,1,2],[]⟩⟩,[(340,.height 5),(340,.height 6),(3320,.height 7),(19791,.vote 1 2),(15729,.vote 2 3),(19757,.vote 3 4),(20472,.vote 4 5),(9861,.vote 5 6),(10392,.vote 6 7)],0x10000000522ed180100000004b07c3801000000043e0b580100000004b07c380100000003cb9a780100000003cb9a780100000003592998010000000345b5200100000002d344400100000002e6b8b801000000027447d801000000039af74c0100000002c98a04010000000260d3600100000001f81cbc0100000001ee628001000000018f661801000000014d98640100000000e4e1c001000000011cf5380100000000bdf8d001000000004dd1e001000000003a5d680100000000137478010000000013747801000000000000000,0x60610340d07404008000000f0200fa7a0be85fce1f41f417c00401fa101f41e860202,12⟩,
  ⟨⟨[0,0,1,1,5,3,23,31],⟨[0,1],[2]⟩⟩,[(34891,.vote 1 2),(20004,.vote 2 3),(22178,.vote 3 4),(8210,.vote 4 5),(3206,.vote 6 7),(2826,.both 5 6),(5652,.late 2 7),(3033,.late 2 8)],0x1000000099f5cc2b100000008acd33dd10000000667492c6100000006affaeb91000000071d04749100000005b18ec27100000004fbd37a4100000004b32299510000000421b8298100000003ba9ff2a100000003caf1ce810000000363d997a10000000548e2372100000003f9a105210000000352006c2100000002aa5fd321000000025f76e7410000000208b08c4100000002428f536100000001b1eccbd1000000010453110100000000ad8cb60100000001b1f9d0a100000000ad97204100000000ad972041000000000000000,0x40000000000000002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,5,3,23,31],⟨[0,1,2],[]⟩⟩,[(38,.height 5),(236,.height 6),(3403,.height 7),(19917,.vote 1 2),(15442,.vote 2 3),(19152,.vote 3 4),(20331,.vote 4 5),(10568,.vote 5 6),(10914,.vote 6 7)],0x100000004dc8b84010000000473585d01000000040a2536010000000473585d0100000003a0f20f0100000003a0f20f010000000337bee801000000032fe8120100000002c6b4eb0100000002ce8bc1010000000265589a01000000039b82750100000002cb48cb0100000002632bf60100000001fb0f210100000001f44e9d010000000192f24c010000000129848d0100000000c711ea01000000012414f30100000000c2b8a201000000001d2eb401000000000d81080100000000022ca401000000000000000,0x70001fc87e103fa70ffc07ff00400f007c00001ffc0fc03fffcfffc8bfffcfc3fe8dfffe7fe1fffe7e0ff45fffb3e0ff43fd06fffc381ff043fffd0ff873fffece3fffd83ff800ffc02,26⟩,
  ⟨⟨[0,0,1,1,5,3,23,35],⟨[0,1],[]⟩⟩,[(1477,.height 6),(11084,.height 7),(28353,.vote 1 2),(8681,.vote 3 4),(34805,.vote 4 5),(346,.successor 2),(4873,.both 3 4),(4528,.both 4 5),(2098,.successor 5),(3755,.slope 6 7)],0x10000000aa64c08a100000009989dc0f100000007f73941e1000000086d20a7e100000007e231d05100000006167c445100000005003e58a100000004eb0e34a1000000062b9322a1000000054ec708f1000000033497d601000000029450280100000004eb1e6111000000045548ab51000000029468bf5100000001fe9a8e4100000003bf9953c10000000168eb050100000003e5cd5df100000001c106cd0100000002ec4ff8c1000000012b51fa0100000004ad9360f10000000417c52fe10000000256cfb45100000001c1108ca100000002ec624841000000012b60a001000000012b5466a1000000000000000,0x1cca2000c060000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,23,39],⟨[0,1],[]⟩⟩,[(1636,.height 6),(11085,.height 7),(28568,.vote 1 2),(8748,.vote 3 4),(34936,.vote 4 5),(4995,.both 3 4),(4311,.both 4 5),(1997,.successor 5),(3726,.slope 6 7)],0x10000000ab819cdb10000000998da94d10000000859ee361100000008b4518f8100000007e1a14e9100000006278b7a910000000545e21ef1000000051bdf0f010000000678b51d9100000005822978410000000364a8e4b100000002b63f6b6100000005edeaa77100000004827cf8b10000000328863961000000021cd8c48100000003e914d711000000018370920100000003feb8e64100000001cc374f6100000002ff0cbb110000000132d0ec010000000431dce76100000001cc39404100000002ff0cbb110000000132d0ec010000000132d2dce1000000000000000,0x39948006030000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,23,43],⟨[0,1],[]⟩⟩,[(2920,.height 6),(8693,.height 7),(25112,.vote 1 2),(22210,.vote 3 4),(38178,.vote 4 5),(2886,.slope 6 7)],0x10000000b082c480100000009bbec210100000009bbec2101000000086fabfa0100000009bbec210100000007236bd30100000007236bd30100000005d72bac01000000062ca11d0100000004e060f60100000004e060f601000000039420cf0100000004e059a301000000043a3d39010000000394197c0100000002edfd1201000000039420cf010000000247e0a80100000002988ef40100000001f26b370100000001f26b3701000000014c477a01000000029871a80100000001f2553e01000000014c38d401000000000000000,0x100201800b00000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,23,47],⟨[0,1],[]⟩⟩,[(2850,.height 6),(8862,.height 7),(25797,.vote 1 2),(21477,.vote 3 4),(38008,.vote 4 5),(3006,.slope 6 7)],0x10000000b2034a00100000009d11f600100000009d11f600100000008820a200100000009d11f60010000000732f4e0010000000732f4e00100000005e3dfa001000000062c7c7e0100000004dd673e0100000004dd673e01000000038e51fe010000000584f1de010000000435dc9e010000000435dc9e0100000002e6c75e01000000038e51fe01000000023f3cbe01000000029e2a800100000001f69fe00100000001f69fe001000000014f15400100000001f69fe001000000014f154001000000000000000,0x80030180000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,23,55],⟨[0,1],[]⟩⟩,[(1891,.height 6),(9736,.height 7),(33226,.vote 1 2),(4105,.vote 3 4),(41704,.vote 4 5),(5415,.both 3 4),(3922,.slope 6 7)],0x100000009136fd76100000007d22c351100000008477d3af100000007429b552100000006858ccdb1000000052218b5b10000000580a39e31000000047bc1b86100000007b75619610000000609aaf911000000044e2e340100000003018783010000000538ded31100000004a94df3210000000288cb53b100000001e2745661000000044e23433100000001b4e0d2010000000454d8cd1100000001f3050601000000033fa0c631000000014cae0401000000033f8e76b1000000014c9f5e01000000014c9f6761000000000000000,0x184000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,23,63],⟨[0,1],[]⟩⟩,[(2559,.height 6),(8493,.height 7),(30368,.vote 1 2),(17794,.vote 3 4),(37819,.vote 4 5),(2967,.slope 6 7)],0x10000000a7fb3c2010000000943807e010000000943807e0100000008074d3a010000000943807e0100000006cb19f60100000006cb19f601000000058ee6b20100000005c0c4cf010000000484918b010000000484918b0100000003485e470100000006fcf8130100000005c0c4cf010000000484918b0100000003485e470100000003485e4701000000020c2b0301000000027866880100000001da4ce60100000001da4ce601000000013c334401000000013c334401000000000000000,0x200400000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,5,3,23,87],⟨[0,1],[]⟩⟩,[(9111,.height 7),(36211,.vote 1 2),(2690,.vote 3 4),(23810,.vote 4 5),(9171,.vote 5 6),(2633,.successor 2),(3844,.both 3 4),(4984,.successor 4),(3773,.wait 5 6 5),(3773,.successor 6)],0x100000009640a736100000008bce999010000000767e33f2100000007bc3bfe2100000007e5a8772100000006219dcf2100000005213cc8e100000005357c4c0100000005356faee100000005356cf591000000035d2a4e61000000035d29a0c100000004494e2bc100000003d346da81000000027108cb4100000001faf9a7810000000341519ac10000000184dec801000000048e9011e100000002a4fba17100000002a4f4cb210000000131715c01000000024e55069100000000ec24bec100000000ec1f4681000000000000000,0x9000010000000000800,6⟩,
  ⟨⟨[0,0,1,1,5,3,23,95],⟨[0,1],[]⟩⟩,[(9177,.height 7),(36331,.vote 1 2),(13559,.vote 3 4),(22478,.vote 4 5),(6014,.vote 5 6),(1244,.successor 2),(2489,.successor 4),(4977,.wait 5 6 5),(3733,.successor 6)],0x10000000b2d6cd2410000000a57d10d21000000093228dce100000009206615410000000a3d1a896100000007e8cf2b6100000006ddced8e100000006b1558d81000000052535e0e100000004de0611c1000000048974d4e100000004424505c100000004424ea70100000003a6a39401000000030acc8f01000000026f12d601000000026f04300100000001d3432401000000040e58daa1000000030ac25a3100000001d3432401000000013782180100000001377fc9c1000000000000000,0x100000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,23,119],⟨[0,1],[]⟩⟩,[(11382,.height 7),(29624,.vote 1 2),(5545,.vote 3 4),(40181,.vote 4 5),(2374,.successor 2),(6634,.both 3 4),(4260,.successor 4)],0x10000000a6bf02c4100000009782ae4610000000978209cd100000008ac5efec100000007e0aa98210000000649246c210000000649200451000000057d5e664100000007e0a7a8410000000714e4924100000004b1a1300100000003e5de1a0100000007a3b4226100000006d7e83cc10000000474adaa2100000003a8e7a44100000005f0e2a86100000002dd2a6e01000000070d45646100000003d0ecc601000000052b7b0451000000028b4884010000000197804c41000000000000000,0x200000200001000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,23,127],⟨[0,1],[]⟩⟩,[(12143,.height 7),(51362,.vote 1 2),(15624,.vote 3 4),(20871,.vote 4 5)],0x10000000d9223e2010000000c36b9e5010000000c36b9e5010000000adb4fe8010000000c36b9e501000000097fe5eb01000000097fe5eb0100000008247bee0100000008247bee0100000006c911f10100000006c911f101000000056da7f401000000097fe5eb0100000008247bee0100000006c911f101000000056da7f401000000056da7f40100000004123df701000000056da7f40100000004123df70100000004123df70100000002b6d3fa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,29,2],⟨[0,1],[]⟩⟩,[(1881,.height 5),(4321,.height 7),(27122,.vote 1 2),(4300,.vote 3 4),(29568,.vote 4 5),(12791,.vote 5 6),(18134,.vote 6 7),(1881,.wait 6 7 7)],0x1000000070f80d1a1000000065903bec1000000067631106100000005ddfd9ac1000000068a6223e100000005278087e100000005134f7461000000047103750100000004311a10410000000384b5872100000003b06dd8610000000304094f41000000039419f521000000031913d12100000002986799410000000217bb61610000000217bb616100000001970f298100000001b84239d10000000141ae8bb10000000095b6b9c100000003c8af6601000000035d0db00100000002f16bfa010000000285ca4401000000021a288e010000000178b5fd010000000142e522010000000142e52201000000010d14470100000000d7436c0100000000a172910100000000a1729101000000006ba1b601000000006ba1b601000000000000000,0x4000001822101040007000000000400000000003c1a301c03800e0000007000000000000000000078389c04e00780000e000000000f1080c0c0100100000000003e30c060600c00006000000180002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,5,3,29,3],⟨[0,1],[]⟩⟩,[(1901,.height 5),(4373,.height 7),(27026,.vote 1 2),(4233,.vote 3 4),(29744,.vote 4 5),(12862,.vote 5 6),(17961,.vote 6 7),(1901,.wait 6 7 7)],0x100000007173318610000000668ccf4c10000000689afa3e100000005ecc081e1000000069e17ad6100000005371761610000000522af57e1000000047e7d3901000000043de5dd41000000038f7fb9a100000003bbaf0be1000000030d48e841000000039bd476a10000000322b90ba100000002a0823a41000000021e4b68e1000000021e4b68e1000000019c14978100000001bd8bd8110000000145890b710000000097a6f4c1000000036635700100000002f96ec201000000028ca81401000000021fe16601000000017cb761010000000146540a010000000146540a01000000010ff0b30100000000d98d5c0100000000a32a050100000000a32a0501000000006cc6ae01000000006cc6ae01000000000000000,0x304424020007000000000400000000007834603803800e000000e000000000003c1c4e023800f00001c000000001e2101020080020000000f8c30181803000180002,9⟩,
  ⟨⟨[0,0,1,1,5,3,29,5],⟨[0,1],[]⟩⟩,[(14056,.height 7),(37865,.vote 1 2),(16844,.vote 4 5),(17211,.vote 6 7),(437,.both 1 2),(4999,.wait 5 6 5),(8506,.nested 6 7),(82,.slope 5 6)],0x10000000d2a8525910000000bb3363bc10000000b887ab4910000000a7fcc96d10000000d16eb423100000009eef3d1f100000009ac129a0100000008a3660c3100000009ac129a0100000007d789d2e100000007cfaa7f71000000062e1a6c9100000006c8ab00d100000006340a160100000005a331512100000004f66c458100000004f66c458100000003b8ce750100000004229538510000000319ed5a51000000013d92d40100000006c71d228100000006284b08c100000005897e71f100000004eaade821000000055a7a40e1000000041ed156e1000000041ae439d100000003142b5a91000000027b519a0100000001dc7d338100000001dc7d3381000000013da8cd0100000001dc5d4e41000000013d917441000000000000000,0x4000000c000180004002002,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,7],⟨[0,1],[]⟩⟩,[(1809,.height 5),(1809,.height 6),(3124,.height 7),(26893,.vote 1 2),(4564,.vote 3 4),(31630,.vote 4 5),(13678,.vote 5 6),(16493,.vote 6 7)],0x10000000795d5600100000006d4f17e01000000071341a40100000006525dc201000000071341a401000000059179e001000000059179e00100000004d095fe01000000049cd47b0100000003dbf09901000000040fb21c01000000034ece3a0100000003f7014f0100000003746d930100000002e74b3401000000025a28d501000000025a28d50100000001cd06760100000001edf84c810000000160d5ed8100000000b2c1b80100000002d4952a0100000002058f1e01000000016a4a950100000001368912010000000102c78f01000000009b448901000000009b44890100000000678306010000000067830601000000000000000,0xc11080810000c000000100000003cd180603800c000300000f0713809c01c0001c0000079040204020000003c4100c0c02004002,9⟩,
  ⟨⟨[0,0,1,1,5,3,29,9],⟨[0,1],[]⟩⟩,[(9873,.height 7),(26265,.vote 1 2),(35728,.vote 2 3),(11737,.vote 4 5),(6315,.vote 6 7),(312,.both 1 2),(231,.nested 2 3),(3566,.wait 5 6 5),(5973,.nested 6 7)],0x100000009703e2001000000086a94160100000007a7b683a100000006eda66ec10000000a067d1c210000000768f5bc2100000006d4447541000000061a379ba10000000650a9230100000005124ebdc10000000585729ec1000000045bda188100000005237cc04100000003e07fe521000000045bcf3281000000037ca91e410000000319ff8cc1000000029d7e618100000002e7f26881000000022def40a100000000df28e801000000061a433c01000000045be4c40100000003ec634c01000000037cbb178100000002e7f7e6c1000000022df3d48100000001be547a81000000014ec2da4100000000df2c9181000000014ece9b4100000000df301881000000000000000,0x44008060006010400300c1c02000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,5,3,29,11],⟨[0,1],[]⟩⟩,[(1145,.height 5),(1145,.height 6),(4962,.height 7),(25812,.vote 1 2),(37607,.vote 2 3),(10219,.vote 4 5),(3515,.vote 5 6),(15595,.vote 6 7)],0x100000007d0aa690100000007012f2d0100000006b94e4c01000000060a954b0100000007a98bc301000000060a954b0100000005e9d31001000000053b1a0f0100000005948105810000000492bd790100000004e7d14201000000040075f681000000053443920100000003d6d1900100000003d6d190010000000328188f010000000328188f0100000002795f8e01000000024daf7901000000019ef67801000000011bed8c0100000001891ac4010000000147964e0100000000c48d6201000000008308ec01000000006246b10100000000418476010000000041847601000000000000000,0x1800184118018823080803800b80e0820c038002e2c0ce160581c018040007000c0300402,8⟩,
  ⟨⟨[0,0,1,1,5,3,29,13],⟨[0,1],[]⟩⟩,[(6941,.height 7),(25792,.vote 1 2),(31340,.vote 4 5),(13562,.vote 5 6),(19425,.vote 6 7),(74,.both 1 2),(1078,.both 5 6),(1789,.nested 6 7)],0x100000007d776104100000007156acf4100000007195ae4a100000006507d66210000000835730d6100000006a7a8e6e100000006c652a8b100000005ef873f810000000587a6b1c100000004bec9f461000000051c291b4100000004443c4a4100000004808670c100000003db3a488100000003ddb3d9a10000000346ae0621000000032d1682a1000000029468b14100000001cc5dec6100000001ab3c0f810000000126ccc0010000000197b948b10000000154543f8100000001145c7b4100000000cfd60a410000000065ae26210000000046cf31410000000063568021000000004237a7c1000000000000000,0x10008080001000003000001c618030180c0060038c380860300e000070820102040200f08601020401002,8⟩,
  ⟨⟨[0,0,1,1,5,3,29,15],⟨[0,1],[2]⟩⟩,[(46553,.vote 1 2),(5482,.vote 2 3),(19285,.vote 4 5),(2648,.vote 5 6),(9495,.vote 6 7),(3949,.wait 5 6 5),(8268,.late 2 7),(4319,.late 2 8)],0x10000000c1ea5efe10000000ac1210141000000078b215e3100000009180185710000000b26c2d25100000009180185710000000683c0b7c100000007a54a92110000000683c0b7c10000000668fc2721000000057c6011510000000545586cf10000000667a6fa0100000004d3ad020100000004d3ad020100000003dc8a680100000003dc8a680100000002e567ce01000000028a572c710000000269de1ff100000000f7229a0100000004bfe13de100000002db81ebf10000000172b3e70100000000f7229a0100000000f728b2c1000000000000000,0x10000036000900b6000000600100040402,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,5,3,29,15],⟨[0,1,2],[]⟩⟩,[(863,.height 5),(863,.height 6),(3356,.height 7),(25839,.vote 1 2),(6669,.vote 3 4),(33250,.vote 4 5),(14726,.vote 5 6),(14434,.vote 6 7)],0x100000005ab39ac0100000005ab39ac010000000519d3fe0100000005ab39ac0100000004886e500100000004886e500100000003f708a20100000003de57d501000000034cf227010000000365a2f40100000002d43d46010000000394456e01000000031b908d0100000002a2dbac01000000022a26cb01000000022a26cb0100000001b171ea01000000019b803d010000000122cb5c0100000000c008280100000000f6e80201000000009424ce01000000004a1267010000000031619a010000000031619a01000000000000000,0x3691244040880000738dca630000000000800000003ddcf9837c20171c01e79a0418e000000f3cc300601800c00060002,9⟩,
  ⟨⟨[0,0,1,1,5,3,29,21],⟨[0,1],[]⟩⟩,[(3853,.height 7),(16459,.vote 1 2),(10314,.vote 2 3),(15307,.vote 3 4),(26652,.vote 4 5),(13745,.vote 5 6),(13287,.vote 6 7),(8,.both 1 2),(123,.both 5 6),(250,.nested 6 7)],0x1000000058d0addd1000000051f4fc44100000004b135a0310000000442bf7b6100000004b05e227100000003d3d47a7100000003d53ec1910000000365c29f810000000364c1c8e100000002f480385100000002f9498b210000000288c5c3a100000003bacd137100000002e5cafa71000000027aa7117100000002105c4e710000000213efd57100000001a7b0f2e100000000e10087f100000000dd46b1c100000000ce2a5201000000002c1880e10000000022ec19510000000027b56c21000000001e46cda10000000010860871000000000b5c4ee1000000000b4ea6f100000000078e2fe1000000000000000,0x6878930003fe7f48bffd02c000ffb3fe9d2fffecc1ffff67e1e2c000001f33801fc00000000ffe0e1ffff47c103fffdcfffe87ffffb0bfffdcfffe87ffff61ffffd80bffc1cfc07f007ff07780f803fe1c3ff67e97081fffdcfffecfe2ffffe7ff07ffe8dfffdcffffa3fffee7ffc3fff45ffff73ffe1fffa1fffa0dffc1cff003ffa007ffec39fffa1e081ffffecf83ffffdbc07fc18001fe0c0007fff7fc39fffd0f8207ffffee7f83fffff77f08ffe0c0603ff8340c30002,29⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,5,3,29,23],⟨[0,1],[2]⟩⟩,[(54217,.vote 1 2),(8515,.vote 3 4),(25926,.vote 6 7),(485,.wait 5 6 5),(561,.late 2 7),(10297,.late 2 8)],0x10000000acaa17a010000000995484f6100000007862d140100000008a1aa966100000009301ce3410000000769b7050100000005bfc735c10000000631c373a100000005bfc735c10000000631c373a100000004dc9446a100000004f9cfe241000000090caf4a01000000081911910100000006f04b720100000005c785530100000005c7855301000000049ebf340100000003162e68610000000289e8bf81000000024d32f60100000000293a18c100000000270d74c1000000000685ec010000000004594801000000001e5ae4c1000000000000000,0x120221010000200210204030000c60300c0500,7⟩,
  ⟨⟨[0,0,1,1,5,3,29,23],⟨[0,1,2],[]⟩⟩,[(252,.height 5),(252,.height 6),(3360,.height 7),(20399,.vote 1 2),(10446,.vote 2 3),(14537,.vote 3 4),(25877,.vote 4 5),(12748,.vote 5 6),(12129,.vote 6 7)],0x100000005035728010000000494ca600100000004263d98010000000494ca600100000003b7b0d00100000003b7b0d00100000003492408010000000341ee540100000002d3618c0100000002da974001000000026c0a78010000000393a44c0100000002c4f62401000000025d9f100100000001f647fc0100000001f647fc01000000018ef0e801000000014470a40100000000dd19900100000000c042c001000000003277ec01000000002b4238010000000015a11c01000000000e6b6801000000000e6b6801000000000000000,0xe41820007fa7e0803fa7e82ffa03ff678616000007120070000003f830ff9a5007fecffa3ffb02fff9ff51ffec07ffdb017f067007c00ff839fe86207ffd80fffb00fc18007c4002,21⟩,
  ⟨⟨[0,0,1,1,5,3,29,29],⟨[0,1],[2]⟩⟩,[(30684,.vote 1 2),(32709,.vote 4 5),(11889,.vote 5 6),(9458,.vote 6 7),(1994,.both 1 2),(2277,.both 5 6),(3644,.nested 6 7),(7345,.late 2 8)],0x100000006feaad071000000066e8e20a100000006d845db510000000601561651000000077e44e5f1000000063a1d68d100000006b342358100000005cce55e81000000052a693501000000045379c2310000000514d2a141000000041f090a61000000034c473bb100000003369c921100000002cce6725100000002a59d6e1100000002a59d6e110000000233786e210000000231738dd100000001b78ce4a100000000d3c5de01000000022f9e184100000001a3b77061000000008becb22100000000d1ce5af1000000008bde0c21000000000000000,0x2000009000000000001000000001000000000800000010000000100000004000004000006,7⟩,
  ⟨⟨[0,0,1,1,5,3,29,29],⟨[0,1,2],[3]⟩⟩,[(41596,.vote 1 2),(24815,.vote 4 5),(5052,.vote 5 6),(7215,.vote 6 7),(2580,.both 1 2),(291,.successor 2),(3499,.both 5 6),(5598,.nested 6 7),(9353,.late 3 8)],0x100000007db0202a10000000846a41f710000000737dc1e31000000096f7c1c9100000007c1b79df100000007d5887101000000071e91b98100000006358eb18100000005229cbe51000000064baa294100000005095259a100000003b46eecb1000000038f6247f10000000323becff100000002ec0ffa7100000002fcb6ac710000000284a08ee100000002cc53f06100000002193dbfd100000000d6dce201000000035ba512410000000284bbb3a100000000d6e6cae1000000014264171100000000d6ee1de1000000000000000,0x8000400006,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,29],⟨[0,1,2,3],[]⟩⟩,[(4384,.height 5),(4384,.height 6),(4384,.height 7),(54700,.vote 1 2),(25246,.vote 4 5),(2168,.vote 6 7),(4732,.both 1 2)],0x10000000ba63d2f010000000833e05c010000000a51607881000000073902b58100000009d279dca100000006bb983c01000000092bbd0a41000000061ecf8401000000076e1b7e0100000004c5e2bc01000000049c1039c100000004c5e2bc0100000003cb05158100000003cb07fc0100000003cb07fc0100000002d02d3c0100000004974b85c1000000027322e00100000000fadac00100000004974b85c1000000027322e00100000000fadac001000000029af3498100000000fadac001000000000000000,0x80080,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,5,3,29,31],⟨[0,1],[2]⟩⟩,[(37155,.vote 1 2),(31882,.vote 4 5),(10578,.vote 5 6),(7760,.vote 6 7),(2661,.both 5 6),(1661,.both 6 7),(3538,.late 2 7),(4765,.late 2 8)],0x100000008511f8d9100000007692b0fa10000000653877e2100000006760593910000000848f77d9100000006ed7e4e3100000005dd733bc100000005fa58d22100000004f80e4ec1000000048fba9b710000000481fa0c6100000004140dda0100000003ec461f51000000034adae151000000034adae15100000002a96fa35100000002a96fa351000000021499398100000001cf49a05100000001b310f59100000000b899152100000001ea429aa100000000a3670f4100000000a3747c21000000000000000,0x80000a00000a0000404000002000000010000000400000180000002,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,31],⟨[0,1,2],[3]⟩⟩,[(49746,.vote 1 2),(24759,.vote 4 5),(3999,.vote 5 6),(7276,.vote 6 7),(3491,.both 5 6),(6982,.late 3 7),(3747,.late 3 8)],0x1000000095e31dbe1000000071b73cd710000000823e501710000000a20d53b61000000085fd563c1000000063af3e1a10000000725888951000000063839fb7100000005af4b4c9100000005614d10c100000004dbba5ab100000004e9267b71000000041a11c971000000041a11c971000000034afd1771000000034afd177100000002833fb4e1000000023ae027c100000002180e039100000000d667b201000000028350f2a100000000d67050e100000000d67050e1000000000000000,0x1400004000202,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,31],⟨[0,1,2,3],[]⟩⟩,[(3839,.height 5),(3839,.height 6),(3839,.height 7),(62152,.vote 1 2),(22609,.vote 4 5),(3198,.vote 6 7),(522,.both 1 2)],0x100000008870d57c1000000074b307d0100000009c6ea1bc1000000072f840541000000072d8410a10000000601af760100000006e37eec01000000056f3d3a010000000594a5cfa1000000044a58c2010000000505bae5a1000000044a58c201000000042eac4a41000000036ead6801000000036ead68010000000293020e010000000320e83b4100000002252c610100000000dbab5a0100000002252c610100000000dbab5a0100000000dbab5a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,29,35],⟨[0,1],[]⟩⟩,[(6838,.height 6),(6838,.height 7),(44361,.vote 1 2),(41963,.vote 4 5)],0x10000000b768d1e0100000009ef471a01000000092ba4180100000008680116010000000b768d1e01000000086801160100000007a45e140100000006e0bb120100000007a45e1401000000069f84bc01000000061d18100100000005183eb80100000006e0bb1201000000061d181001000000061d18100100000005183eb80100000005183eb80100000003d22f0a01000000030e8c0801000000024ae90601000000018746040100000003d22f0a01000000030e8c0801000000030e8c0801000000024ae90601000000024ae906010000000187460401000000000000000,0x6000000100000018000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,39],⟨[0,1],[]⟩⟩,[(7184,.height 6),(7184,.height 7),(39669,.vote 1 2),(38778,.vote 4 5),(7184,.both 1 2)],0x100000009720fac0100000008b3a1d9010000000d40d5118100000008d4e510010000000aca9b9e010000000758096a010000000b264fa7010000000739d2b0010000000a8e2e2a0100000006f54fa00100000008901e0941000000055a3d4001000000068a803a01000000066c498001000000057873fa01000000055a3d4001000000055a3d40010000000403adf00100000004ef6dda0100000002689b9001000000019b126001000000033624c00100000002689b900100000002689b9001000000019b126001000000000000000,0x40000060000000e000010000200000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,29,43],⟨[0,1],[]⟩⟩,[(6814,.height 6),(6814,.height 7),(49255,.vote 1 2),(37117,.vote 4 5)],0x10000000b6c40660100000009e659f201000000092366b8010000000860737e010000000b6c4066010000000860737e01000000079d80440100000006da8d0a01000000079d80440100000006b38f9801000000061799d0010000000513aad801000000079d80440100000006b38f9801000000061799d0010000000513aad8010000000554a6960100000003cec02201000000030bcce8010000000248d9ae010000000185e67401000000030bcce8010000000248d9ae010000000185e67401000000000000000,0x100000100000018000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,47],⟨[0,1],[]⟩⟩,[(6069,.height 6),(7876,.height 7),(37693,.vote 1 2),(40486,.vote 4 5),(6972,.both 1 2),(904,.slope 6 7)],0x1000000092ae03701000000087209acc10000000cdcd87be100000008924a48010000000a794142810000000720abd9810000000ad22f6d410000000703520d010000000a31c7f9e100000006a7bbc301000000082f32cf310000000506c88101000000064308bee10000000682168e0100000004f90c078100000004dbb23b010000000533bc128100000003a4c3d78100000004ca2531810000000256695c01000000018ef0e80100000002567f5501000000018eff8e01000000000000000,0x40000060000000e0000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,29,55],⟨[0,1],[]⟩⟩,[(6100,.height 6),(6100,.height 7),(48370,.vote 1 2),(39431,.vote 4 5)],0x10000000a39d6040100000008dcca8c01000000082e44d001000000077fbf14010000000a39d60401000000077fbf140100000006d13958010000000622b39c0100000006d139580100000005e887080100000005742de001000000048b7b90010000000766d08b6100000005ffcc10010000000622b39c0100000004c5a82401000000048b7b900100000003689cac0100000002ba16f001000000020b913401000000015d0b7801000000020b913401000000015d0b7801000000000000000,0x20000001800000038000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,5,3,29,63],⟨[0,1],[]⟩⟩,[(4734,.height 6),(7533,.height 7),(48804,.vote 1 2),(37528,.vote 4 5),(1400,.slope 6 7)],0x10000000a482b730100000008e93542010000000839b68001000000078a3f11010000000a482b7301000000078a3f110100000006dac04f01000000062b48e00100000006dac04f0100000005b81df7010000000575a19441000000044f1b0501000000072627498100000005c731188100000005c731188100000004683ae78100000004683ae781000000030944b68100000002bdddbc01000000020e664d01000000015eeede01000000015efd8401000000000000000,0x18000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,93],⟨[0,1],[]⟩⟩,[(8225,.height 7),(28166,.vote 1 2),(39119,.vote 4 5),(19959,.vote 5 6),(339,.both 1 2),(209,.successor 2),(105,.successor 4),(3878,.wait 5 6 5)],0x100000007e5918c7100000007150c3f210000000715197c0100000006225be801000000088121cee1000000069baee921000000069bbc260100000005a8fe9201000000052f96b721000000043cdb7b8100000004b639612100000003c37e2581000000034a2cb7b100000002d0d95a8100000002d0cd24e10000000257785b01000000025769b50100000001de0c5f01000000043571d901000000037bb120a100000001d6a36601000000016c15002100000000f2b71a81000000000000000,0x120a60000000000000000000240000000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,29,95],⟨[0,1],[]⟩⟩,[(7870,.height 7),(29274,.vote 1 2),(38937,.vote 4 5),(20160,.vote 5 6),(3759,.wait 5 6 5)],0x100000007b156b58100000006da4395a100000006b1e9ad2100000005ef0381810000000826f8eca10000000664a5b8a1000000063c4bd021000000057965a48100000004ef96792100000004188359410000000479f89c2100000003a2e57c41000000032d3eeb0100000002b7a10e0100000002b7a10e010000000242033101000000024203310100000001cc655401000000049b9c67b10000000358fd8ad100000001c253340100000000eb446e41000000000000000,0x120a6000000000000000000023000000000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,3,29,127],⟨[0,1],[]⟩⟩,[(11996,.height 7),(50988,.vote 1 2),(37016,.vote 4 5)],0x10000000c10dff4010000000ab9aaa0010000000ab9aaa0010000000962754c010000000c10dff4010000000962754c010000000962754c01000000080b3ff801000000080b3ff80100000006b40aa40100000006b40aa401000000055cd55001000000080b3ff80100000006b40aa40100000006b40aa401000000055cd55001000000055cd5500100000004059ffc01000000055cd5500100000004059ffc0100000002ae6aa801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,2],⟨[0,1],[]⟩⟩,[(6598,.height 7),(31528,.vote 1 2),(29357,.vote 4 5),(10948,.vote 5 6),(15196,.vote 6 7),(2383,.wait 5 6 5),(3991,.nested 6 7)],0x1000000078610a4c100000006b324dba10000000627614e2100000005d36ec64100000007978bed61000000061e01896100000005923dfbe1000000053e4b740100000004add6ea210000000414029b810000000418b397e1000000037edf4941000000037edd154100000002e9b9c30100000002e9b9c30100000002549670c100000002549670c100000001bf731e810000000174e6805100000000952c7a0100000004519c05c100000003c94679a1000000033426a141000000037eb9646100000002e9998c010000000209e6f08100000001bf59db410000000174c16a41000000012a345501000000012a34550100000000dfa73fc100000000dfa73fc100000000951a2a810000000095258641000000000000000,0x20006000180000300002000000000001c4202080400200000000001e60700260c01c0000038000000000e0000000,8⟩,
  ⟨⟨[0,0,1,1,5,3,31,3],⟨[0,1],[]⟩⟩,[(6570,.height 7),(31069,.vote 1 2),(29683,.vote 4 5),(11094,.vote 5 6),(15236,.vote 6 7),(2373,.wait 5 6 5),(3975,.nested 6 7)],0x1000000074506d94100000006abdb73e10000000620a8916100000005cd169d41000000078f497fa100000006175943a1000000058c2661210000000538946d0100000004a8b85561000000040f8cf0010000000414362521000000037b0abfc1000000037b07a34100000002e685730100000002e685730100000002520342c100000002520342c100000001bd8112810000000173427e7100000000947cb20100000003c56bf9e10000000330e57c41000000037b2822a100000002e6a1a5010000000207d8810100000001bd94a9c1000000017353344100000001290f5d0100000001290f5d0100000000decb85c100000000decb85c1000000009487ae810000000094854cc1000000000000000,0x180404010000000000001c4202080600040000003cc0e004c07003800000e0000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,5,3,31,5],⟨[0,1],[]⟩⟩,[(12713,.height 7),(39550,.vote 1 2),(15418,.vote 4 5),(359,.vote 5 6),(19679,.vote 6 7),(4591,.wait 5 6 5),(7691,.nested 6 7)],0x10000000c377f66510000000ad818ad710000000b337df65100000009a966ab510000000c12d2f8d1000000093b6162d1000000098a997e0100000007fa5929f100000008ccf6bf91000000072645bca10000000742a6c91100000005ac3d6bf1000000063beab001000000059ce43d01000000052edef481000000047d824ac1000000047d824ac1000000035e20588100000002ce6076d1000000011f5c740100000006b60d7bc100000005bba46ac1000000059cd73d71000000049c45236100000004df33299100000003c83060a100000003e4916d1100000002ddd649f1000000023ecee10100000001af1b28c100000001af1b28c1000000011f677081000000011f571e41000000000000000,0x40000000180001c004906000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,7],⟨[0,1],[]⟩⟩,[(6018,.height 7),(28003,.vote 1 2),(5038,.vote 3 4),(31970,.vote 4 5),(12738,.vote 5 6),(10420,.vote 6 7),(2173,.wait 5 6 5),(3641,.nested 6 7)],0x1000000075a21582100000006b3c91281000000066d381aa1000000066069b04100000006b8a159a10000000560470da10000000514ddcea100000004c84fe601000000044490006100000003b842998100000003bc8382a10000000330361bc1000000035022cd81000000033041cac100000002741f8f81000000022028cf41000000022028cf4100000001981c51810000000154052df1000000008803560100000003b859024100000002a8428e0100000001dc36ec8100000001982c19c10000000154361dc100000000cc20784100000000cc207841000000008815a581000000008800cec1000000000000000,0x30148004000000000075000818020020000e6260260180020000e00000000000001d00040800000002,8⟩,
  ⟨⟨[0,0,1,1,5,3,31,9],⟨[0,1],[]⟩⟩,[(9027,.height 7),(26897,.vote 1 2),(37567,.vote 2 3),(10409,.vote 4 5),(7379,.vote 6 7),(3260,.wait 5 6 5),(5461,.nested 6 7)],0x100000008cbba6e8100000007d2365e0100000007690ba5c10000000664bf8be100000009190c3ec100000006c666054100000006b086e001000000059453400100000005c99f6c4100000004b12c3981000000051cd1ca6100000003fc3e562100000004d11455c1000000039a9e7da100000003fc44f701000000033036ce4100000002e21806c1000000026428a58100000001fe1af04100000000cc0c54010000000582d58b8100000003fc3ba60100000003e65c80c100000003302f0ac100000002b8acce6100000001fe1f842100000001981ffb01000000013217fc4100000000cc0ffd8100000000cc093901000000000000000,0x10002018000300104000c00607004000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,11],⟨[0,1],[]⟩⟩,[(6551,.height 7),(25865,.vote 1 2),(38152,.vote 2 3),(9231,.vote 4 5),(2829,.vote 5 6),(14650,.vote 6 7),(1018,.wait 5 6 5),(1705,.nested 6 7)],0x1000000073be062c100000006832ece81000000064662d781000000059274f7210000000727cbc00100000005b0f1d601000000058ba0854100000004e6978d8100000005165f70910000000448b5cd41000000047a66924100000003cde6f0c100000004d749b0c100000003a0c8dc2100000003bf45bb010000000314c6e14100000002fc62fbc1000000026a4807810000000194b80f0100000001154a5401000000017e3cf801000000013e87d98100000000bf1d9c81000000007f66bf01000000005f8d0f41000000003fb35f81000000003fb6dd81000000000000000,0x600018418380188270406007001301c0820c01c00171620c70583607000c080007000c03004002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,5,3,31,13],⟨[0,1],[]⟩⟩,[(4833,.height 7),(21975,.vote 1 2),(8039,.vote 3 4),(31833,.vote 4 5),(15614,.vote 5 6),(16304,.vote 6 7),(524,.wait 5 6 5),(878,.nested 6 7)],0x10000000652e4938100000005ca069f0100000005ce25fd010000000544a0580100000005c736a20100000004b2aabc0100000004b99a1701000000042d44750100000003faa841010000000371ca4c8100000003987edc010000000309593d0100000003d28e4101000000035d8ddc8100000002dbfe23010000000266fdbe81000000025a6e698100000001e56e05010000000123e61c0100000000e24e920100000000bf38860100000000a40a2d0100000000806bdd0100000000626d870100000000313951810000000020d0e1010000000020cbc501000000000000000,0x6e622590110e200000fbee2c7c600000000006200000000001fbfe736303f1c01fd9c000fd3800001f4e000003f7fbcfe25f8005fa7007fbef147103edc000001fdfde6181e303c601c6001c600003fbfde68c0fc7007e9c0007c6000003f7380000000000003f79c0008822000000000006,14⟩,
  ⟨⟨[0,0,1,1,5,3,31,15],⟨[0,1],[2]⟩⟩,[(48082,.vote 1 2),(16322,.vote 4 5),(9211,.vote 6 7),(4847,.wait 5 6 5),(8119,.nested 6 7),(13420,.late 2 8)],0x10000000c8adf64910000000b17ee52b100000009a1bd035100000009814ba3b10000000bcff259d1000000099e54ce51000000085eec2ac1000000084b722d71000000078bdcb3c100000006f9b24661000000065750b21100000005ecba71f1000000065a7d39c1000000055b88f9e1000000057892248100000004bd5df2c10000000449394841000000038e05168100000002f65c4b51000000012f535e0100000004bd75b36100000002f66a06f100000001c70d87c1000000012f5e5a81000000012f5cde41000000000000000,0x8008202002000,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,15],⟨[0,1,2],[]⟩⟩,[(4333,.height 7),(25633,.vote 1 2),(6827,.vote 3 4),(32091,.vote 4 5),(15076,.vote 5 6),(14577,.vote 6 7),(547,.wait 5 6 5),(916,.nested 6 7)],0x1000000052af85f6100000005150f1ba100000004b415fbc1000000052808c8210000000430191a21000000041d1f6da100000003b936b681000000038466bfa10000000309e6b44100000003252fbfa100000002b13cf341000000035a89280100000002f4c4e9010000000281e62c01000000021c21ed01000000020f076f0100000001a94330010000000107fe488100000000c385b60100000000ab1fde810000000066abd141000000003353a601000000002237c40100000000223c4941000000000000000,0x1efecc48140110e200001fbee7d8cbf180180000000018800000001fdff39fcf06fe100bf1c01fefbceca7881fa70000001fefef2c303e300f8c03c6001e300002,14⟩,
  ⟨⟨[0,0,1,1,5,3,31,21],⟨[0,1],[2]⟩⟩,[(49906,.vote 1 2),(7370,.vote 3 4),(13125,.vote 4 5),(8249,.vote 6 7),(3414,.wait 5 6 5),(6570,.nested 6 7),(10836,.late 2 8),(532,.slope 5 6)],0x10000000a907434210000000963986d610000000837c16861000000088112ece100000009075e68210000000741e43ba10000000672473be10000000602b58a61000000068c3272f100000005f0afe5410000000553cce5a1000000049e8362e100000005c1d7778100000004fcb79981000000043797bb81000000037277dd8100000003d073ec8100000002dc560701000000026245db2100000000f41a3c010000000335d6a0f1000000031461314100000002777e31a1000000023c41cce1000000016e32568100000000f4218f0100000000f41da681000000000000000,0x2010200000c8000400100400c002,7⟩,
  ⟨⟨[0,0,1,1,5,3,31,21],⟨[0,1,2],[]⟩⟩,[(4002,.height 7),(21187,.vote 1 2),(9717,.vote 2 3),(14202,.vote 3 4),(26345,.vote 4 5),(12345,.vote 5 6),(11022,.vote 6 7),(441,.wait 5 6 5),(739,.nested 6 7)],0x1000000053911800100000004c26d92f10000000451b4824100000004c3050f6100000003de06036100000003ddb52851000000036a5784810000000364beeb6100000002ee25380100000002f9943a210000000282fa86c1000000038929cd4100000002bd66b7410000000257852c4100000001f1a3a14100000001fc35edc100000001910b3c8100000000f1e9a98100000000bab5da010000000079e783610000000060a8bd01000000006c17bf210000000052d8f8c100000000296f4cc1000000001b9f8881000000001b99e7c1000000000000000,0x40c40074000e505d01e80400008000000c61e2401d9d1e85ecf47d81f60163000070734003d87a008002002,12⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,5,3,31,23],⟨[0,1],[2]⟩⟩,[(48164,.vote 1 2),(1070,.vote 2 3),(7898,.vote 3 4),(14315,.vote 4 5),(8152,.vote 6 7),(3748,.wait 5 6 5),(6277,.nested 6 7),(10376,.late 2 8)],0x10000000aa43cb44100000009856f87c10000000814b0c1810000000875e4c28100000008f533c4010000000742f9bf01000000066276bc8100000006100ebb8100000005f99ab7c100000005cd6e894100000004e721c4610000000494b84aa100000005b72260c100000004cb9615c1000000040df529c10000000350543dc100000003aa1f4d4100000002bf98d981000000024a68294100000000ea8bf201000000030dcab341000000024a5a6da1000000015fc1704100000000ea80f58100000000ea942f01000000000000000,0x80204001031000100080400c002,7⟩,
  ⟨⟨[0,0,1,1,5,3,31,23],⟨[0,1,2],[3]⟩⟩,[(56269,.vote 1 2),(8709,.vote 3 4),(5352,.vote 4 5),(4910,.vote 6 7),(185,.wait 5 6 5),(7618,.nested 6 7),(12389,.late 3 8),(4567,.slope 5 6)],0x1000000084da0041100000006f687e68100000007424bbc9100000007e5d0f1d100000005df58e4b100000004f00fd961000000047c660cd1000000050b4e562100000004e95fffd100000003bcf86a31000000034ff02e710000000666770581000000058bf7f68100000004b178e78100000003d6f9d8810000000443f3cb810000000332f7c30100000002aa6114b10000000110ffb20100000001b666f1e100000000a576f9810000000199748e810000000110f85f010000000110e791c1000000000000000,0x1003004082000320040802,7⟩,
  ⟨⟨[0,0,1,1,5,3,31,23],⟨[0,1,2,3],[]⟩⟩,[(1549,.height 5),(7463,.height 7),(62703,.vote 1 2),(17644,.vote 4 5),(4728,.vote 6 7),(4116,.nested 6 7),(1798,.slope 5 6)],0x1000000060e0433010000000511167181000000070609da0100000005025e220100000005025e220100000004008846010000000511167181000000043b6984010000000400884601000000031c230901000000041127a5010000000373fc0c81000000036543bd0100000002c3300a0100000002fe114801000000023e8cf60100000001decacd0100000000bf84520100000001fcdc8e01000000013d583c01000000011f467b0100000000bf84520100000000bf845201000000000000000,0x800084400,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,29],⟨[0,1],[2]⟩⟩,[(33309,.vote 1 2),(3012,.vote 3 4),(32028,.vote 4 5),(11842,.vote 5 6),(7738,.vote 6 7),(2084,.wait 5 6 5),(3491,.nested 6 7),(6497,.late 2 8)],0x10000000793b2f58100000006df693e01000000060dd5e0510000000640291d4100000006d9a8562100000005c9c383810000000504a0a501000000050a4a5501000000040f1cc06100000003beb11c4100000003f4bbd261000000038b57f80100000003926ed941000000033c424d4100000002be008641000000023fbebf41000000023fbebf4100000001da752e81000000017a0c03c100000000ac013401000000019ab79c610000000187545c01000000008272c68100000000826ecf01000000000000000,0x4000000002000000000000400000000002000000000010000000004000000010000000000000000006,7⟩,
  ⟨⟨[0,0,1,1,5,3,31,29],⟨[0,1,2],[3]⟩⟩,[(44851,.vote 1 2),(26258,.vote 4 5),(5985,.vote 5 6),(6381,.vote 6 7),(3035,.wait 5 6 5),(5084,.nested 6 7),(8405,.late 3 8)],0x1000000078a5f6721000000066766bee10000000691c2438100000008bd918b41000000075dd39821000000065f3804e100000006653674810000000507a8cbc100000004a087fc4100000004ff7a11c10000000473fc2d4100000003e293d1010000000348f0c3010000000348f0c30100000002af4db50100000002af4db501000000023a07bc0100000001dafa899100000000be07760100000002665ff4c10000000239e5cb4100000000bdf8d00100000000bdf42b41000000000000000,0x100002002,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,29],⟨[0,1,2,3],[]⟩⟩,[(3755,.height 5),(3755,.height 6),(3755,.height 7),(60286,.vote 1 2),(23484,.vote 4 5),(1601,.vote 6 7),(3364,.both 1 2)],0x1000000098bd92ef100000006fb9c2c8100000008ea272201000000064944b7010000000815286d8100000005b950d981000000078d1eff91000000053306cc41000000062cabb531000000040b97158100000004126343c1000000040b97158100000003593fa0010000000334ba33810000000334ba3381000000025ddd5181000000021928350100000000d6dce20100000003bea85181000000021928350100000000d6dce20100000000d6dce201000000000000000,0x40040,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,31],⟨[0,1],[2]⟩⟩,[(32658,.vote 1 2),(1078,.vote 3 4),(32738,.vote 4 5),(12499,.vote 5 6),(8151,.vote 6 7),(2198,.wait 5 6 5),(3682,.nested 6 7),(6995,.late 2 8)],0x10000000798873d8100000006d64c61c100000005e7a8b4810000000608456b810000000764457f21000000063f89694100000005368fca81000000057182730100000004666618a1000000040fb0f9010000000411d3b4a100000003d574868100000003a4f71c81000000032b24968100000002fce153810000000273a30c810000000273a30c810000000204bab7010000000198ec8da100000000bd924601000000019cbdb4810000000089962b010000000089915e81000000000000000,0x4000204000000000080000000000800000000800000004000000100000002,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,31],⟨[0,1,2],[3]⟩⟩,[(43411,.vote 1 2),(27579,.vote 4 5),(6962,.vote 5 6),(6176,.vote 6 7),(2916,.wait 5 6 5),(4884,.nested 6 7),(8073,.late 3 8)],0x1000000073e047281000000062687afc1000000064f38b40100000008651f2c21000000071346108100000005d8da6ec100000006247a520100000004d4ae94210000000471a1370100000004870153210000000446e2d50100000003bb1fb801000000032794b901000000032794b901000000029409ba01000000029409ba0100000002236d9a0100000001c83a344100000000b679de010000000223753b0100000000b679de0100000000b6817f01000000000000000,0x1000008002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,5,3,31,31],⟨[0,1,2,3],[]⟩⟩,[(3361,.height 5),(3361,.height 6),(3361,.height 7),(66410,.vote 1 2),(21317,.vote 4 5),(2192,.vote 6 7)],0x1000000078117510100000006609d380100000008a1916a0100000006609d380100000006609d38010000000540231f0100000005ef4fd90100000004c203860100000004dffa6c0100000003bf805301000000047fd1b90100000003bf80530100000003bf80530100000002ff2eed0100000002ff2eed01000000023edd870100000001e0cb7f0100000000c051660100000001e0cb7f0100000000c051660100000000c0516601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,35],⟨[0,1],[]⟩⟩,[(6318,.height 6),(6318,.height 7),(49120,.vote 1 2),(38245,.vote 4 5)],0x10000000a97643601000000092ddf6201000000092ddf620100000007c45a8e010000000a9764360100000007c45a8e0100000007c45a8e01000000065ad5ba01000000078819c001000000061e94ec01000000061e94ec0100000004b5101801000000065ad5ba0100000005a613500100000005a613500100000004b510180100000004b51018010000000387cc1201000000021e473e01000000016984d4010000000387cc120100000002d309a80100000002d309a801000000021e473e01000000021e473e01000000016984d401000000000000000,0x30000000c00000038000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,31,39],⟨[0,1],[]⟩⟩,[(6424,.height 6),(6424,.height 7),(49175,.vote 1 2),(37978,.vote 4 5)],0x10000000ac4e1b80100000009554c280100000009554c280100000007e5b698010000000ac4e1b80100000007e5b6980100000007e5b69801000000067621080100000007a87300010000000638dd70010000000638dd700100000004c947e001000000072debd00100000005be5640010000000638dd700100000004c947e00100000004c947e0010000000396f5e8010000000227605801000000016f95900100000002df2b200100000002276058010000000227605801000000016f959001000000000000000,0x3000000c00000038000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,31,43],⟨[0,1],[]⟩⟩,[(885,.height 6),(11568,.height 7),(36535,.vote 1 2),(45670,.vote 4 5),(5341,.slope 6 7)],0x1000000098a7be1010000000826336201000000082633620100000006c1eae301000000098a7be10100000006c1eae30100000006c1eae301000000055da26401000000055da2640100000003f959e50100000003f959e501000000029511660100000003f9529201000000034731fc0100000002950a130100000001e2e97d0100000002951166010000000130c8e701000000021677bb0100000001644fd20100000002c8825801000000021661c2010000000164412c01000000000000000,0x18080000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,47],⟨[0,1],[]⟩⟩,[(5097,.height 6),(7410,.height 7),(51608,.vote 1 2),(34728,.vote 4 5),(1156,.slope 6 7)],0x10000000a7bc104010000000915ed03010000000915ed030100000007b01902010000000a7bc1040100000007b019020100000007b0190201000000064a4501010000000745521ba100000005e44d7d0100000005d779cc010000000471a5cb01000000070aa50d0100000005a4d10c0100000005a0559601000000043a8195010000000491b70581000000032be304810000000218c8fe010000000165db54010000000218b305010000000165ccae01000000000000000,0x200000200000018000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,55],⟨[0,1],[]⟩⟩,[(4051,.height 6),(7140,.height 7),(48698,.vote 1 2),(38566,.vote 4 5),(1545,.slope 6 7)],0x1000000096149010100000008211bac0100000008211bac0100000006e0ee5701000000096149010100000006e0ee570100000006e0ee570100000005a0c10201000000060400b90100000004c3d364010000000521c0cd0100000003e1937801000000060400b90100000004c3d3640100000005324a330100000003f21cde010000000383a60f0100000002b1ef890100000001e0390301000000014026020100000001e04efc01000000014034a801000000000000000,0x400000000000000c0000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,63],⟨[0,1],[]⟩⟩,[(4058,.height 6),(7264,.height 7),(48717,.vote 1 2),(38358,.vote 4 5),(1603,.slope 6 7)],0x1000000097d7009010000000839833b010000000839833b0100000006f5966d01000000097d70090100000006f5966d0100000006f5966d0100000005b1a99f0100000006771af86100000005358bb201000000052f3cf30100000003eb5025010000000682ee9e81000000053f01d081000000053f01d08100000003fb15028100000003fb15028100000002b728348100000001e5e335010000000143ecce010000000143ecce01000000000000000,0x400000000000000c0000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,95],⟨[0,1],[]⟩⟩,[(5842,.height 7),(26179,.vote 1 2),(5188,.vote 3 4),(38986,.vote 4 5),(21015,.vote 5 6),(2790,.wait 5 6 5)],0x100000006a1a194410000000601fa418100000005ef407b41000000056d8c3581000000060d33884100000004beeb5c4100000004a0f84f4100000004104a830100000003aa01a741000000030a5a54810000000352b0234100000002b308d08100000002b30d2e01000000025bbbaa0100000002046a260100000001ad18a20100000001ad18a2010000000155c71e01000000027c208c21000000014e482c0100000000ae9eaa81000000000000000,0x509054c000000000000000000000024040000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,31,127],⟨[0,1],[]⟩⟩,[(10804,.height 7),(39767,.vote 1 2),(49429,.vote 4 5)],0x10000000addf1bc0100000009a8d6e00100000009a8d6e0010000000873bc04010000000addf1bc010000000873bc04010000000873bc0401000000073ea12801000000073ea128010000000609864c010000000609864c0100000004d46b7001000000073ea128010000000609864c010000000609864c0100000004d46b700100000004d46b7001000000039f509401000000039f509401000000026a35b801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,3,35],⟨[0,1],[]⟩⟩,[(21303,.height 6),(5176,.vote 1 2),(20329,.vote 4 5),(11654,.both 1 2),(5932,.successor 2),(9649,.gap 3 5),(14514,.both 4 5),(11443,.successor 5)],0x10000000daee278210000000ec2f467a10000000cf6fd2b110000000be2cb25310000000c8b1cfa6100000009baa87c8100000008a6b4f061000000079288b3c100000008a6b82d210000000738807021000000045663a561000000034242fb410000000bebaf608100000009c6a1dae100000007427948e100000005736069910000000573647581000000023431980100000007305d0de1000000056448e311000000033c263a6100000002281b894100000002281ec601000000000000000,0x34c00000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,5,3,39],⟨[0,1],[]⟩⟩,[(21527,.height 6),(671,.vote 1 2),(25264,.vote 4 5),(761,.successor 0),(10355,.both 1 2),(11116,.both 3 4),(20710,.both 4 5),(9594,.successor 5)],0x10000000e95bd17f10000000e7ff996010000001000e7e9010000000eab820a510000000ae4de83910000000955e0fde10000000aab465fe10000000955dfd3c10000000aab43aa2100000008e40dbfa10000000555a251c100000004003a6ac10000000c00ac87b10000000c00ac542100000006ab0b2f5100000006ab0b601100000006ab07fce100000002aacfce0100000006ab0bd9f100000002aad2e54100000002aad02f81000000000000000,0xd3000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,43],⟨[0,1],[]⟩⟩,[(21330,.height 6),(4344,.vote 1 2),(11127,.vote 3 4),(27201,.vote 4 5),(7940,.both 1 2),(4283,.successor 2),(16463,.both 4 5),(7313,.successor 5)],0x100000011469407310000001146913fa10000001026e8cae10000000ea7bcca61000000107dc271210000000d89bd38a10000000c0abc8d910000000a8b94a621000000079369df810000000617462471000000060e564eb1000000048f3699610000000dad93aa710000000b7a1039910000000a2fbabd8100000007a84db77100000004b316b90100000003220f2601000000047d4015b100000002fe2f0661000000000000000,0x119080000,5⟩,
  ⟨⟨[0,0,1,1,5,3,47],⟨[0,1],[]⟩⟩,[(22484,.height 6),(3556,.vote 1 2),(11604,.vote 3 4),(33095,.vote 4 5),(538,.successor 0),(7315,.both 1 2),(14631,.both 4 5),(6778,.successor 5)],0x100000012ca462df100000011da2d9011000000129ed3091100000010dd90aba100000010fd64c2710000000e0aeba1010000000e0acf92d10000000c4987e42100000008c6c0a7f100000007056fa631000000070566669100000005441415610000000e1e565db10000000cffb515110000000a882acb6100000008c6c9d43100000005440e8a010000000382b45c010000000382b9e761000000000000000,0x8c8400000,5⟩,
  ⟨⟨[0,0,1,1,5,3,55],⟨[0,1],[]⟩⟩,[(18273,.height 6),(14104,.vote 1 2),(32657,.vote 4 5),(6736,.both 1 2),(3515,.successor 2),(4011,.both 3 4),(7231,.gap 3 5),(6736,.both 4 5),(6736,.successor 5)],0x10000000ce4b15ee10000000ce4aa0cd10000000c3fb853310000000af5a41c310000000a5085d4f100000007bc6aa4f100000007bc76d651000000067262f8e10000000a509ccde100000008987f82d1000000052850280100000003de3bf1010000000a507e1ad100000008987c3d010000000528401af100000003de3922e100000006725e0d51000000029427060100000002942437e1000000000000000,0x480000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,63],⟨[0,1],[]⟩⟩,[(19723,.height 6),(7662,.vote 1 2),(12835,.vote 3 4),(59781,.vote 4 5)],0x1000000131172e10100000010dd2b50010000001194c67c810000000f607eeb810000001124614b010000000d39ad66010000000d39ad66010000000b0565d5010000000b0565d50100000008d11e440100000008d11e4401000000069cd6b3010000000c749c2e010000000af7efc98100000008d11e4401000000069cd6b301000000069cd6b30100000004688f2201000000000000000,0x820000000000,5⟩,
  ⟨⟨[0,0,1,1,5,5,2],⟨[0,1],[]⟩⟩,[(8571,.height 6),(26059,.vote 1 2),(7429,.vote 3 4),(18552,.vote 4 5),(31452,.vote 5 6),(1559,.both 3 4),(2494,.nested 4 5),(3883,.both 5 6)],0x1000000082405dc110000000729eae6d100000006fdf375b100000006b0fbdf4100000006b9d2cd91000000052897f59100000004d264b41100000004751871c1000000041c616f0100000003b6ead6c10000000306995fd10000000298f871a100000003a587007100000002cac43981000000028647b4d100000001db64cfd1000000028652b15100000001db6df791000000019a8a25f1000000011c948be100000002951f20b100000002294e7161000000023ea9afc10000000144900c01000000011f5ace2100000000ef777911000000005fcf59e1000000011f3ba221000000005fbc1a61000000005fc36d61000000000000000,0x200444000000a000001a1000400020002,6⟩,
  ⟨⟨[0,0,1,1,5,5,3],⟨[0,1],[]⟩⟩,[(8760,.height 6),(32030,.vote 1 2),(4337,.vote 3 4),(18372,.vote 4 5),(28721,.vote 5 6),(1528,.both 3 4),(2445,.nested 4 5),(3806,.both 5 6)],0x10000000828f6e20100000007398e2de1000000070562352100000006a7ab556100000006f4195501000000055647d5010000000501ca5661000000049c129441000000044517c39100000003ce6a6541000000032a90132100000002b4d68c4100000003b8c6988100000002d65a9ff1000000029be473a100000001e73959c1000000029bdb4be100000001e73206c100000001b1356c61000000012b7a20c1000000021e5179610000000233420c41000000013e1c62610000000119a4320100000000eaadcd31000000005de24ac100000001199b2c01000000005ddf9c81000000005ddbf301000000000000000,0x410000046910000023486000460004690002,7⟩,
  ⟨⟨[0,0,1,1,5,5,5],⟨[0,1],[]⟩⟩,[(16984,.height 6),(28774,.vote 1 2),(13744,.vote 4 5),(10156,.vote 5 6),(5287,.both 1 2),(5287,.both 3 4),(8459,.nested 4 5),(11308,.nested 5 6)],0x10000000b3cb8d6b10000000a044dc1110000000e96e1e2f10000000ac89516910000000a044dc111000000073a8660510000000ac8951691000000079ca995e10000000983ce2a210000000657e33b310000000657e33b3100000003ce59980100000008e156201100000005b56f13e100000005b56f13e1000000032be9535100000005b5749221000000032bede731000000032bede7310000000144c888010000000983bfc2f10000000657d73a910000000657d73a9100000003ce4ffde100000005b5749221000000032bede731000000032bede7310000000144c8880100000005b5662af1000000032be1e691000000032be1e6910000000144beede1000000032be67a710000000144c297610000000144c29761000000000000000,0x40601b1110102,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,5,5,7],⟨[0,1],[]⟩⟩,[(9880,.height 6),(32575,.vote 1 2),(4780,.vote 3 4),(19873,.vote 4 5),(23689,.vote 5 6),(1808,.both 3 4),(2893,.nested 4 5),(4502,.both 5 6)],0x100000009142e398100000007fd503e8100000007d0b29121000000076fa24a6100000007aa786fc100000005dc963fc1000000058b9aa8e1000000052112d24100000004ba3cbf9100000004463d59110000000379cc43a100000002fc554d4100000004349a82010000000338d657f100000002e76815c100000002232c531100000002e7629781000000022327bf3100000001d71081e10000000146aa6bc1000000029a35a241000000014d138f010000000115934bb1000000006f0075c1000000014d344101000000006f12a381000000006f0efa01000000000000000,0x2000391001c8c1058016002,7⟩,
  ⟨⟨[0,0,1,1,5,5,9],⟨[0,1],[]⟩⟩,[(2155,.height 5),(5377,.height 6),(14649,.vote 0 1),(29634,.vote 1 2),(5946,.vote 3 4),(19519,.vote 4 5),(20571,.vote 5 6),(1115,.both 1 2),(76,.successor 2),(958,.nested 4 5)],0x1000000072435ff410000000671235d31000000074e4df551000000061c85940100000006bcf20c2100000005003bc861000000057624768100000004642e8701000000043564fe910000000345adcd0100000003794feda100000002abd77a0100000003464b30610000000278d0bb810000000267f35ef100000001bcb7a8010000000278bcaeb100000001cd82f90100000001bca79dc10000000133aca601000000015469212100000000cb5f836100000001510f951100000000c928950100000000ab3a945100000000447e2e0100000000ab43bc11000000004485810100000000447d7be1000000000000000,0x70301d1000000069a0c0034c1000030d341800698000010d3000000006,7⟩,
  ⟨⟨[0,0,1,1,5,5,11,2],⟨[0,1],[]⟩⟩,[(12203,.height 7),(23829,.vote 1 2),(14980,.vote 4 5),(14573,.vote 5 6),(13258,.vote 6 7),(2883,.both 1 2),(243,.successor 3),(3157,.nested 4 5),(6617,.both 5 6),(8257,.nested 6 7)],0x10000000bce859d310000000a95d4aae10000000b4e91580100000009b406a0510000000c78ab78c100000009b41023010000000a1185767100000008d23f8921000000078c51e501000000062cc098b1000000066b152771000000054af462e10000000705f4c12100000005962e75c100000005ba8a73b1000000046917898100000004abe0d781000000038748f69100000003a6733df100000002a577a2210000000468fc44710000000469070c710000000234813c4100000002347f69e100000000e1cabc0100000006f4aa9331000000062cdefee100000005bbf6525100000005bbffd501000000054b14992100000003167b06b100000002a5942ee100000002f0ce41c100000002349cb3810000000152ce209100000000e1e22a2100000002a568419100000002a56e1ac100000000e1cfdaa100000000e1ce6581000000000000000,0x3000b00980200000000000000200000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,5,5,11,3],⟨[0,1],[]⟩⟩,[(12321,.height 7),(25725,.vote 1 2),(15124,.vote 4 5),(14682,.vote 5 6),(10786,.vote 6 7),(2911,.both 1 2),(246,.successor 3),(3188,.nested 4 5),(6681,.both 5 6),(8336,.nested 6 7)],0x10000000b748daf710000000ab01d4ba10000000b6ab1364100000009cc1f98910000000c9759e04100000009cbedad810000000a2a5bbfb100000008e7f6e921000000079f169141000000063c155df1000000067ae822b10000000557fa8be1000000071778a9c100000005a41ce7c100000005c8c2853100000004740cc94100000004b781f241000000039011295100000003af7a8bb100000002ac0434a10000000473eaceb10000000473fb74910000000239fdba41000000023a0f0f0100000000e4060601000000063bff2da100000005ca047d9100000005c9d292810000000557ded121000000031e0048f100000002abe879e100000002f80ad5c10000000239fdba410000000156021a5100000000e3f828a100000002abee045100000002abf6574100000000e3f828a100000000e4060601000000000000000,0x4a002c08000000004000000c000100800000,7⟩,
  ⟨⟨[0,0,1,1,5,5,11,5],⟨[0,1],[]⟩⟩,[(9241,.height 5),(5134,.height 6),(5134,.height 7),(27131,.vote 1 2),(12946,.vote 4 5),(13825,.vote 5 6),(12507,.vote 6 7),(9974,.both 1 2),(4107,.nested 4 5)],0x10000000d9b4a74210000000c9f775501000000119f60d2d10000000c9f7432810000000fa28cb2010000000b79b2410100000010799bbed10000000b79af1e810000000c756e8cb10000000808638c010000000b4fa978b100000006e29e78010000000c30acdd8100000007448555c10000000a0f4bd02100000005bcd4d02100000008baae0bb1000000049714500100000006fbbe6fc100000003714f3c010000000529f568a100000005bcd4d02100000002de6cb20100000002de681e210000000125c514010000000be2876ed100000007757d58810000000b4fa4e4d100000006e29ace8100000007de5a3cb1000000040431c601000000074b77b2b100000003714f3c0100000007de55a8d100000003d33619c1000000069dfc942100000002de681e21000000054316d1c100000001b8a79e01000000041d51bdc10000000125c5140100000003714b92810000000125c514010000000125c16a81000000000000000,0x110000000400000300000010000820002,6⟩,
  ⟨⟨[0,0,1,1,5,5,11,7],⟨[0,1],[]⟩⟩,[(6817,.height 5),(3787,.height 6),(3787,.height 7),(32619,.vote 1 2),(20511,.vote 4 5),(15463,.vote 5 6),(13985,.vote 6 7),(3030,.nested 4 5)],0x10000000c7172da810000000ad5b805810000000a285aeb01000000094fa949010000000d347c0d8100000009fd066381000000094fa949010000000876f7a70100000006c58d100100000005ecdb6e0100000005ecdb6e01000000051429cc010000000674574481000000055c6ffe81000000055c6ffe81000000043b8151c1000000043b782a010000000362c688010000000362c68801000000028a14e6010000000555373d41000000043b8151c1000000021dbc1501000000021dc53cc100000000d8b1a201000000058089f0010000000514311f0100000002f66db701000000028a14e60100000002d25b1881000000021dc53cc100000001450a730100000000d8b1a201000000028a1c390100000000d8b1a20100000000d8b8f501000000000000000,0x20c40004000000002000200000c092040000000000002,6⟩,
  ⟨⟨[0,0,1,1,5,5,11,9],⟨[0,1],[]⟩⟩,[(14718,.height 7),(24850,.vote 1 2),(26367,.vote 2 3),(3994,.vote 4 5),(3542,.vote 6 7),(2898,.both 1 2),(1771,.nested 2 3),(3870,.nested 4 5),(8110,.both 5 6),(9881,.nested 6 7)],0x10000000aa6f0abd100000009678748b10000000a5c99aaa1000000083ccfb1d10000000c55f2e34100000009ba2ff8510000000b496bd15100000008a61e5e210000000715eb32210000000567d582e10000000780c190810000000567d5d7410000000716051af10000000567ea3d210000000780e0a7e10000000567efc01100000004e3e94391000000033e55ee2100000004e308f2e1000000033e5862410000000650f75fc10000000567c81ba100000002b3df79f100000002b3f962c10000000114c67e01000000089d50bfe10000000650febc210000000780b872210000000567ce3df100000004426e168100000002b3e59c4100000004428d2de100000002b3ff8511000000022f18b7e10000000114cb664100000003de945661000000033e3ffe810000000114b916c10000000114cdd101000000000000000,0x80000000011024000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,5,5,11,11],⟨[0,1],[]⟩⟩,[(11746,.height 7),(31136,.vote 1 2),(20653,.vote 2 3),(7366,.vote 4 5),(5217,.vote 5 6),(6435,.vote 6 7),(3088,.nested 4 5),(6473,.both 5 6),(7886,.nested 6 7)],0x10000000a56087cc10000000905fa36c100000008707b741100000007d99ed9110000000b19a577a100000009e88b5de100000007d99ed91100000008919c44510000000588f9177100000004f21c7c7100000004f21c7c71000000052d4ccde10000000588ede0d100000004d38136c100000004d38136c100000004505fb481000000037e55b2d100000002e77917d100000002e77917d10000000296a0cba10000000523aefdd1000000045076e09100000002283b704100000002282d6c0100000000dcdef80100000006314c18a1000000052d5be8210000000296afe5e1000000022832488100000000dce2dba1000000032c3217f10000000296b3554100000000dcea2ea100000000dcdef801000000000000000,0x10000000220440000002,6⟩,
  ⟨⟨[0,0,1,1,5,5,11,13],⟨[0,1],[]⟩⟩,[(8294,.height 5),(4608,.height 6),(4608,.height 7),(46292,.vote 1 2),(11844,.vote 4 5),(14460,.vote 5 6),(6209,.vote 6 7),(3686,.nested 4 5)],0x10000000f23ed8c810000000d2ef67a810000000c5c08ad010000000b545cad010000001011389e810000000c274a7a810000000b545cad010000000a4cb0ad01000000083d6000010000000735b400010000000735b40001000000062e08000100000007da72aec10000000685e103810000000685e10381000000052652d84100000005265c0001000000041eb00001000000041eb000010000000317040001000000067d16a5c1000000052652d84100000002932e0001000000029324d8410000000107ac000100000006b1d6ad01000000062e00ad01000000039ada00010000000317040001000000036edd0381000000029324d841000000018b8200010000000107ac00010000000316fcad010000000107ac00010000000107a4ad01000000000000000,0x48a40092290002401202,6⟩,
  ⟨⟨[0,0,1,1,5,5,11,15],⟨[0,1],[]⟩⟩,[(6814,.height 5),(3785,.height 6),(3785,.height 7),(45362,.vote 1 2),(15742,.vote 4 5),(14242,.vote 5 6),(7242,.vote 6 7),(3028,.nested 4 5)],0x10000000c6fe3af010000000ad45c1f010000000a27115401000000094e7cfe010000000d32d6e90100000009fbc7c901000000094e7cfe010000000875e8a80100000006c4b1560100000005ec1d000100000005ec1d0001000000051388aa0100000006736b0fc1000000055bab7601000000055bab7601000000043ae5ae01000000043ae5ae01000000036251580100000003625158010000000289bd020100000005549f4301000000043b0a4d01000000021d852681000000021d72d70100000000d894560100000005139750010000000289cba801000000021d72d70100000000d89456010000000289da4e0100000000d8a2fc0100000000d8945601000000000000000,0x808480000202120000224080891248002,7⟩,
  ⟨⟨[0,0,1,1,5,5,11,21],⟨[0,1],[]⟩⟩,[(4086,.height 5),(4086,.height 6),(4086,.height 7),(33409,.vote 1 2),(23155,.vote 4 5),(20010,.vote 5 6),(11168,.vote 6 7)],0x10000000bdf6fb4010000000a80bb6e010000000a0bd4ac0100000009220728010000000c545676010000000996edea010000000922072801000000083839a401000000074e6c200100000006649e9c0100000006649e9c01000000057ad118010000000505ea5601000000041c1cd201000000041c1cd20100000003324f4e01000000049103940100000003a736100100000003a736100100000002bd688c01000000049103940100000003a7361001000000024881ca01000000015eb4460100000000e9cd840100000003a736100100000003324f4e0100000003324f4e0100000002bd688c0100000001d39b0801000000015eb44601000000015eb4460100000000e9cd840100000000e9cd8401000000000000000,0x420000000000000002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,5,5,11,23],⟨[0,1],[]⟩⟩,[(3549,.height 5),(3549,.height 6),(3549,.height 7),(33692,.vote 1 2),(1364,.vote 3 4),(23812,.vote 4 5),(19765,.vote 5 6),(10719,.vote 6 7)],0x10000000ac50daa01000000099470b501000000092ee70e010000000863d3c0010000000ab5849d0100000008544ab30100000007eec10c010000000723adbe0100000006589a7001000000058d872201000000058d87220100000004c273d401000000045cea2d010000000391d6df010000000391d6df0100000002c6c3910100000003f7608601000000032c4d3801000000032c4d3801000000026139ea0100000003f7608601000000032c4d380100000001fbb0430100000001309cf50100000000cb134e0100000002c6c39101000000026139ea0100000001309cf50100000000cb134e0100000000cb134e01000000000000000,0x240000000400242000000000000040024000000000006,7⟩,
  ⟨⟨[0,0,1,1,5,5,11,29],⟨[0,1],[]⟩⟩,[(4152,.height 5),(4152,.height 6),(4152,.height 7),(35251,.vote 1 2),(22843,.vote 4 5),(20135,.vote 5 6),(9315,.vote 6 7)],0x10000000c108810010000000aac2998010000000a355f70010000000947cb20010000000c8752380100000009be9548010000000947cb2001000000085a36d001000000076ca28001000000067f0e3001000000067f0e3001000000059179e001000000051aafb801000000042d1b6801000000042d1b6801000000033f87180100000004a3e5900100000003b651400100000003b651400100000002c8bcf00100000004a3e5900100000003b65140010000000251f2c80100000001645e780100000000ed945001000000033f87180100000002c8bcf00100000001645e780100000000ed94500100000000ed945001000000000000000,0x240000000000000000006,6⟩,
  ⟨⟨[0,0,1,1,5,5,11,31],⟨[0,1],[]⟩⟩,[(3785,.height 5),(3785,.height 6),(3785,.height 7),(36163,.vote 1 2),(23272,.vote 4 5),(19957,.vote 5 6),(9253,.vote 6 7)],0x10000000aff885e0100000009baa9dd01000000094e5fb2010000000875cb5c010000000b6bd2890100000008e21587010000000875cb5c01000000079d37060100000006c4a2b00100000005ec0e5a0100000005ec0e5a0100000005137a040100000004a72fd90100000003ce9b830100000003ce9b830100000002f6072d01000000043ae5ae01000000036251580100000003625158010000000289bd0201000000043ae5ae010000000362515801000000021d72d7010000000144de810100000000d89456010000000289bd020100000000d894560100000000d8945601000000000000000,0x90000000008400000000000090000000006,7⟩,
  ⟨⟨[0,0,1,1,5,5,11,37],⟨[0,1],[]⟩⟩,[(9853,.height 6),(16429,.height 7),(37970,.vote 1 2),(16781,.vote 4 5),(4728,.both 1 2),(8761,.nested 4 5),(4380,.successor 5),(1098,.slope 6 7)],0x100000012479c94c10000000fe8e3984100000015849af53100000010b9c2fb41000000110b4fdb410000000d764828c1000000120c969ec10000000d764aabe10000000e247a37810000000a4cbf53010000000bcffa570100000007f450630100000010ff9fadc10000000cd95d54e10000000ef96556a10000000ab54830410000000b3519484100000007c00628010000000912d9cb8100000005d0049e0100000008911149c1000000089113008100000003abdfe901000000061e922ce100000002729f0a010000000bba5212310000000828c24a41000000097b95edc1000000061e922ce100000006504567c100000003abee8f0100000004ce5ad20100000002729f0a010000000272a2b381000000000000000,0x3100001000040000,5⟩,
  ⟨⟨[0,0,1,1,5,5,11,39],⟨[0,1],[]⟩⟩,[(10243,.height 6),(14340,.height 7),(41022,.vote 1 2),(17681,.vote 4 5),(4422,.both 1 2),(8194,.nested 4 5),(4097,.successor 5)],0x1000000111935af010000000ee1b29ae100000014208cc9810000000fa5094e810000000ff152fca10000000c9796890100000010e1ef15e10000000c97908b410000000dd4ccc14100000009ebce6e010000000b58d5048100000007a1b27c0100000010e1ef15e10000000c97908b410000000ea4ebca710000000a4d72c4810000000b58d5048100000007a1b27c0100000009130230c100000005b945dd0100000008035e654100000008035a7c01000000036f29eb0100000005b93cb541000000024a1bf20100000007a1a77f8100000005b93cb541000000036f29eb01000000024a1bf201000000024a149f01000000000000000,0x18c000010000300000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,5,5,11,45],⟨[0,1],[]⟩⟩,[(10952,.height 6),(16095,.height 7),(24001,.vote 1 2),(19336,.vote 4 5),(4865,.both 1 2),(10912,.gap 1 3),(9015,.nested 4 5),(4508,.successor 5),(318,.slope 6 7)],0x10000000e768e73110000000d3e597ae100000013a402caa10000000d3418718100000013fac9aff10000000ddab28a81000000156b9b34510000000ddab12fa10000000e4a8536a10000000815eed5010000000ef12288a10000000856615e0100000011d7d177210000000b67ee710100000012f6b529e10000000b3eff50c10000000c7e5b36210000000649d37a810000000c7c44bb9100000006355ea98100000008d0f8f2e100000008d0f5fb8100000003c7488301000000064c0687210000000284d13e010000000c9a92e951000000064c18d6a100000007628a2fa10000000284dfe4010000000284cd9481000000000000000,0x30000002000001808400000,6⟩,
  ⟨⟨[0,0,1,1,5,5,11,47],⟨[0,1],[]⟩⟩,[(7768,.height 6),(17618,.height 7),(26553,.vote 1 2),(17750,.vote 4 5),(4567,.both 1 2),(10242,.gap 1 3),(8462,.nested 4 5),(4231,.successor 5),(2810,.slope 6 7)],0x10000000d0352a9310000000bde50f3e100000011df80e0f10000000bd4bc720100000012c092ef510000000d00bfa741000000141ad6df710000000d00d258410000000cda126a6100000007070a33010000000dd6345641000000075b7f4b01000000100bcc36710000000a0107c78100000010e9c3036100000009daa2ad810000000b065dbfe100000005335588810000000adff8a5e1000000052022fb81000000084644b9e100000008464d2801000000038bd4c90100000005e91676c1000000025d38860100000005e928c641000000025d472c01000000025d3fd901000000000000000,0x30000004000002002000000000002,6⟩,
  ⟨⟨[0,0,1,1,5,5,11,53],⟨[0,1],[]⟩⟩,[(4155,.height 6),(16363,.height 7),(43915,.vote 1 2),(29462,.vote 4 5),(6104,.slope 6 7)],0x1000000100d2c3e010000000dc225ec010000000ca3fd16010000000b7e79ed010000000dc225ec010000000b771f9a010000000b7e79ed0100000009bedadc81000000080df0720100000006e86d490100000006e86d490100000005c2ea2001000000080df0720100000006e86d490100000006e86d490100000005c2ea200100000005c2ea2001000000049d66f701000000049d66f7010000000377e3ce0100000006e112f60100000005bb8fcd010000000370897b010000000370897b01000000024b06520100000004960ca4010000000370897b010000000370897b01000000024b065201000000000000000,0x100c000000000000000000000000000002,6⟩,
  ⟨⟨[0,0,1,1,5,5,11,55],⟨[0,1],[]⟩⟩,[(3777,.height 6),(16436,.height 7),(39975,.vote 1 2),(33482,.vote 4 5),(6330,.slope 6 7)],0x10000000faa1126010000000d67c4b7010000000d67c4b7010000000b257848010000000d8db4a1010000000b4b6832010000000c0c361b010000000999b8068100000008e32bd90100000006a0df6a0100000007c201f801000000057fb5890100000008e32bd90100000006a0df6a0100000007c201f801000000057fb5890100000006a0df6a01000000045e92fb01000000057fb58901000000033d691a0100000006c6cf540100000005a5acc601000000036367aa01000000036367aa010000000242451c0100000003637da301000000024253c201000000000000000,0x800000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,5,11,61],⟨[0,1],[]⟩⟩,[(4771,.height 6),(16295,.height 7),(34233,.vote 1 2),(35197,.vote 4 5),(3742,.gap 1 3),(5762,.slope 6 7)],0x10000000f39be44010000000d4a1980010000000e5c2f84010000000b60e4af010000000ef65668010000000bc583f6010000000d8838d2010000000a017cf7810000000adf883a8100000007819b27010000000969fb910100000006328d3a010000000adf883a8100000007819b27010000000969fb910100000006328d3a0100000008702d5f01000000055c6ec60100000006a7864b8100000003d7d93c0100000007101bfa0100000005e2c1fb0100000003880dfd0100000003880dfd01000000025ab3fe01000000045e2c7101000000025ab3fe01000000000000000,0x22000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,5,11,63],⟨[0,1],[]⟩⟩,[(4912,.height 6),(15810,.height 7),(34918,.vote 1 2),(35282,.vote 4 5),(3629,.gap 1 3),(5449,.slope 6 7)],0x10000000efe8c75010000000d158396010000000e43ec94010000000b5752bb810000000eb4d1f2010000000b944e4e010000000d4c302b0100000009d7a8f5810000000ad9ae6d01000000078540fd81000000098c62f0810000000637f581010000000ad9ae6d01000000078540fd81000000098c62f0810000000637f581010000000888d1f70100000005684e530100000007079caf0100000003e7190b0100000006f295620100000005ca27270100000003794ab10100000003794ab1010000000250dc76010000000250dc7601000000000000000,0x110000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,5,11,75],⟨[0,1],[]⟩⟩,[(364,.height 4),(18539,.height 7),(9465,.vote 1 2),(12878,.vote 4 5),(9294,.vote 5 6),(9892,.both 1 2),(2974,.successor 2),(5310,.successor 3),(6918,.nested 4 5),(14838,.both 5 6),(9529,.successor 6)],0x10000000ec5f4ab410000000ec5f51f8100000012c07220410000000d6f10226100000010e1d088010000000dc414b3c10000000d6ee6e9e10000000c6d32b1c10000000c888ffbd1000000080e6403a1000000080e4888a1000000070c8c89410000000c7ae3bcc1000000080e714ce1000000080e55d1e100000006b6b07fe100000007689b9a0100000004072fd5e1000000040722186100000003055e51c100000009bce90321000000093d41b9a10000000508eee9b10000000508ff854100000002038e6c0100000005b5bc9ca10000000560a628810000000203971bc10000000203a46501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,5,11,79],⟨[0,1],[]⟩⟩,[(19763,.height 7),(7852,.vote 1 2),(13952,.vote 4 5),(7881,.vote 5 6),(391,.successor 0),(10637,.both 1 2),(5710,.successor 3),(7613,.nested 4 5),(15956,.both 5 6),(10247,.successor 6)],0x10000000f872a94510000000f1a3df4e100000014bcffb1510000000ee3c014c1000000119de1fba10000000e204a9f610000000ee38c34210000000dd36eec010000000d4b392f310000000882299ac100000008820705010000000771dbdf810000000d3af59fe1000000088230b1c100000008820e1c0100000007171b058100000007dec173a1000000044119524100000004410807610000000330cf04810000000aef5ec1410000000aa288aa210000000551420b2100000005514ae7e10000000220828801000000066184668100000002207f1a810000000220863181000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,5,5,11,95],⟨[0,1],[]⟩⟩,[(19950,.height 7),(38761,.vote 1 2),(10284,.vote 5 6),(141,.successor 0),(7608,.wait 1 2 1),(4161,.successor 3),(11628,.both 5 6),(7467,.successor 6)],0x10000000e625f06c10000000d6c3572c100000010f920ab610000000c8e3da7810000000fbf61f7e10000000c0f1837e10000000c8e31ec810000000b29117fe10000000f93fe2f210000000b291a44410000000b290f704100000009c3ee87810000000a7684c19100000006f9b1c60100000006f9ab750100000005948aa0e100000008d5dc234100000005948e62c1000000059488f8c1000000042f67a8810000000a32f33181000000094ce9f84100000006f9aed9e1000000042f6cab0100000002ca48720100000002ca436f81000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,1,5,5,11,111],⟨[0,1],[]⟩⟩,[(30110,.height 7),(21574,.vote 1 2),(13904,.vote 4 5),(8603,.wait 1 2 1),(17206,.nested 4 5),(8603,.successor 5)],0x1000000180937638100000015a1e56a810000001bddf3685100000015a1e914010000001a23a89ec1000000133a9371810000001976a16f51000000133a971b010000001171ee9b210000000c0499dd010000000e78c8a221000000099d47e4010000001976a16f51000000133a971b010000001632307a2100000010062d78810000000ea5a76711000000099d47e4010000000bb7b91f410000000735f5eb0100000010d341788100000010d34522010000000735f5eb010000000c04a304c100000004cea3f20100000004ceab4501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,5,11,127],⟨[0,1],[]⟩⟩,[(23961,.height 7),(60394,.vote 1 2),(15645,.vote 4 5)],0x1000000180ba5f281000000155e1e5781000000155e1e578100000012b096bc81000000180ba5f28100000012b096bc8100000012b096bc8100000010030f218100000010112da2010000000d63a607010000000d63a607010000000ab61e6c0100000010112da2010000000d63a607010000000d63a607010000000ab61e6c010000000d63a607010000000ab61e6c010000000ab61e6c01000000080896d10100000010030f21810000000d55878681000000080896d101000000080896d101000000055b0f3601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,5,13],⟨[0,1],[]⟩⟩,[(3786,.height 5),(5421,.height 6),(17511,.vote 0 1),(33019,.vote 1 2),(4701,.vote 3 4),(18519,.vote 4 5),(13402,.vote 5 6),(1959,.both 1 2),(1683,.nested 4 5)],0x100000007daf48e41000000070fb534f10000000874959d5100000006cab9d4a100000007be735761000000059f24d2a1000000069765ef51000000050b9f848100000004cf6973b1000000037fd09d01000000043450dcb100000002e4b80601000000045651a59100000002fe3b6541000000033a5af1d1000000021a3649a100000002ed2fb21100000001d149c501000000021a284eb10000000136312e010000000259b9ce5100000001690bfa81000000012cd5e9b1000000007855aa01000000012ce3a551000000007860a6810000000078557761000000000000000,0x20c0034c30034c000669860069800269800006,7⟩,
  ⟨⟨[0,0,1,1,5,5,15],⟨[0,1],[]⟩⟩,[(1818,.height 5),(5646,.height 6),(15981,.vote 0 1),(35740,.vote 1 2),(4332,.vote 3 4),(19464,.vote 4 5),(16211,.vote 5 6),(808,.nested 4 5)],0x1000000076799700100000006920d7801000000069ee60b0100000005fd5d810100000006f1706a010000000546587a0100000005181c8a0100000004769400010000000402fe28010000000361759e010000000361759e0100000002bfed1401000000033382ec01000000027514ec01000000027514ec0100000001b6a6ec01000000028622280100000001e4999e0100000001e4999e01000000014311140100000000ad60c4010000000039caec010000000039caec01000000000000000,0xc00006990c00d300000334c8600698000269802,7⟩,
  ⟨⟨[0,0,1,1,5,5,21],⟨[0,1],[]⟩⟩,[(1232,.height 5),(8881,.height 6),(25363,.vote 0 1),(52314,.vote 1 2),(5189,.vote 3 4),(4725,.vote 5 6),(1148,.both 1 2),(1148,.both 3 4)],0x100000007d612894100000006da68ebc10000000726b513a1000000060ca36da100000007196e0081000000050ecabf81000000052120c441000000044d9387c10000000521f53a41000000044e67fdc1000000044e67fdc1000000039e1cf60100000005ba0afcc100000004c33b8b81000000036db1ca4100000002bd66c281000000033980a0c10000000289359901000000028935990100000001fc2cc601000000013d4b8c8100000000b0441be100000000b0441be100000000467ee00100000000b04b07c100000000468469810000000046846981000000000000000,0xa01083810606108c08821106,7⟩,
  ⟨⟨[0,0,1,1,5,5,23,2],⟨[0,1],[]⟩⟩,[(5899,.height 5),(12654,.height 7),(41006,.vote 1 2),(4743,.vote 3 4),(17719,.vote 6 7),(3183,.both 1 2),(5495,.both 3 4),(2545,.successor 4),(6755,.nested 6 7)],0x10000000ecce191c10000000cf7132e610000000ee7ea5c610000000c8673b3210000000c086d34e1000000090277e4210000000a9bcb99710000000859acb2310000000c99f5052100000009e38b6bd100000008cd1e78710000000697b316210000000b5c221481000000093aa250610000000713382c91000000054616ab2100000008cd1be3810000000697b0ef5100000005a90a79a100000003f49dbc8100000005eeef8411000000034bdbd501000000034bd9ae3100000001518b2201000000083529e7c100000007082115610000000740472b21000000046510ed2100000004650b4c3100000005eeea05d1000000034bd74121000000049d3b596100000001fa3ad621000000034bd51a510000000151877881000000034bd9ae3100000001518b22010000000151896961000000000000000,0x622900030030080801000000800000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,5,5,23,3],⟨[0,1],[]⟩⟩,[(6091,.height 5),(13066,.height 7),(42264,.vote 1 2),(3787,.vote 3 4),(16230,.vote 6 7),(3287,.both 1 2),(5674,.both 3 4),(2628,.successor 4),(6975,.nested 6 7)],0x10000000ee46497710000000d6314d2810000000f643895210000000ceedb0bf10000000c6cadcd21000000094d86f4610000000af43cf7a1000000089f43dee10000000d03009c310000000a35f49c2100000009167b01f100000006cea196210000000bbadafc010000000977f65c41000000074e36b8e100000005720af60100000009167bdd5100000006cea24cf100000005d83a38a10000000415933c8100000006206334610000000367531501000000036753cbd1000000015c87a2010000000742b27981000000077cbc83f10000000489ac3d610000000489acf8e100000006205db62100000003674e812100000004c3b5fa01000000020ab7e10100000003674f37f1000000015c83f881000000036753cbd1000000015c87a201000000015c883441000000000000000,0x480410000100000400000002,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,5],⟨[0,1],[]⟩⟩,[(9387,.height 5),(20137,.height 7),(25543,.vote 1 2),(9090,.vote 6 7),(12297,.both 1 2),(8744,.both 3 4),(4051,.successor 4),(10750,.nested 6 7)],0x10000001230142f71000000106f74df410000001b59891a21000000133ba2d0c10000001149b424e10000000c3d3a3ba1000000143d6b4ed10000000d49ce8501000000172aba28410000000fbc64b10100000010bb02f1910000000a7d9b4241000000143d6335110000000d49c793810000000e2dd4b281000000086482908100000010bafc00110000000a7d9579010000000b57d41221000000064b5b530100000009710d0781000000053ed23501000000053ecc6bc1000000021920e20100000012105c81f10000000b8a3225410000000c9b013c4100000006fe6bdf010000000fd2c711410000000971020b010000000a6fa04b91000000053ec90d410000000c9afb730100000006fe64ed8100000007e2720c810000000325b05b810000000a6f995a11000000053ec34401000000061901dd210000000219198f01000000053ecc6bc1000000021920e20100000002191c4101000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,7],⟨[0,1],[]⟩⟩,[(7003,.height 5),(15023,.height 7),(34885,.vote 1 2),(4012,.vote 3 4),(12338,.vote 6 7),(9174,.both 1 2),(6523,.both 3 4),(3022,.successor 4),(8020,.nested 6 7)],0x10000000d91a428d10000000c42f377a100000013d9160b110000000eded076010000000ce5cab3810000000921896a010000000e74a1db9100000009e9e3e93100000010af8f22410000000bbd5043d10000000bf574f76100000007d3930a010000000f1aea9cb10000000acf6926010000000a049a04010000000642e27be10000000bf568ac3100000007d388cb510000000803a7f5c100000004b2250601000000070b2b3dd100000003e9c9850100000003e9bf46510000000190b70201000000089bf46e010000000537bee331000000070b2b3dd100000003e9c98501000000057a853ca1000000025918f6e100000003e9bf46510000000190b7020100000003e9bf46510000000190b702010000000190aecfe1000000000000000,0x2000010000,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,9],⟨[0,1],[]⟩⟩,[(6368,.height 5),(6368,.height 6),(6368,.height 7),(46555,.vote 1 2),(15416,.vote 3 4),(18924,.vote 6 7)],0x10000001021a380010000000dff11a0010000000d2a8390010000000bbe2250010000000f6b72e0010000000b264f20010000000ada6588010000000903bd400100000009b9ede00100000007d416e0010000000903bd4001000000071de6400100000009f6a8c001000000088a478001000000071de6400100000005b18500010000000667b5a00100000004fb54600100000005b1850001000000044523c00100000004be998001000000038ef32001000000022291e001000000016c6140010000000903bd4001000000062afac00100000005b185000100000004be99800100000004be998001000000038ef3200100000002d8c28001000000022291e001000000022291e001000000016c614001000000016c614001000000000000000,0x20000010001c00002002002,6⟩,
  ⟨⟨[0,0,1,1,5,5,23,11],⟨[0,1],[]⟩⟩,[(5263,.height 5),(5263,.height 6),(5263,.height 7),(45934,.vote 1 2),(17887,.vote 3 4),(20390,.vote 6 7)],0x10000000d550c3c010000000b915225010000000ae1a6388100000009b47f7e810000000cbe78df01000000093704b10100000008f8474a4100000007734a9a010000000809ddf701000000067854ff0100000007734a9a0100000005e1c1a201000000083c0f1601000000070ee85c0100000005e1c1a20100000004b49ae801000000054b2e4501000000041e078b0100000004b49ae8010000000387742e0100000003ebd66c0100000002f0e0d10100000001c3ba1701000000012d26ba010000000518fd260100000003ebd66c0100000002f0e0d10100000001c3ba1701000000012d26ba01000000012d26ba01000000000000000,0x10000800000042040020008002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,5,5,23,13],⟨[0,1],[]⟩⟩,[(7079,.height 5),(7079,.height 6),(7079,.height 7),(44588,.vote 1 2),(15250,.vote 3 4),(15501,.vote 6 7),(3424,.both 1 2)],0x100000010b1c884010000000ebb597301000000104396d9010000000d0dc66281000000108b77ab010000000baf79d5010000000d3ef322810000000a05672a010000000bc54fd50100000008b3d997010000000afac7b00100000007e95172010000000c1a597101000000097e61bc0100000008f038dd01000000065441280100000007f11c09010000000589b90301000000072693e40100000004bf30de010000000546364c0100000003f4a8b901000000025f986f010000000195104a0100000007b53a1f810000000546364c01000000063b96d20100000003f4a8b901000000043107ff01000000025f986f010000000331eb2b010000000195104a010000000195104a01000000000000000,0x2000e00000200006,6⟩,
  ⟨⟨[0,0,1,1,5,5,23,15],⟨[0,1],[]⟩⟩,[(6111,.height 5),(6111,.height 6),(6111,.height 7),(50313,.vote 1 2),(16374,.vote 3 4),(14982,.vote 6 7)],0x10000000f7af97c010000000d6e7695010000000ca27c90810000000b44cff6810000000ecc232f010000000ab31d61010000000a6a44164100000008a69a7a01000000095570c7010000000783354f0100000008a69a7a0100000006d45f0201000000098fb8360100000008320b9c0100000006d45f02010000000576b26801000000062588b50100000004c7dc1b010000000576b26801000000041905ce01000000048d94ac01000000036a2f8101000000020c82e701000000015dac9a01000000048d94ac01000000036a2f8101000000020c82e701000000015dac9a01000000015dac9a01000000000000000,0x1000000002,6⟩,
  ⟨⟨[0,0,1,1,5,5,23,21],⟨[0,1],[]⟩⟩,[(10621,.height 5),(10621,.height 6),(10621,.height 7),(39871,.vote 1 2),(3823,.vote 3 4),(2427,.vote 6 7),(10554,.both 1 2),(11463,.both 3 4)],0x1000000126a547fa10000001036f9227100000016934eac11000000104f04c6a10000000fff2305510000000b1710c0d100000010093922410000000b170a1b410000001945de392100000011af01bee1000000115f1d4f010000000b16fa90810000001081b5cef10000000b776dd8a10000000b3f97bb8100000006578839e10000001207cbda610000000ba7902c910000000b690266a100000006578074810000000b3f685b1100000005ef58a3010000000667d54fb1000000025fbd0e01000000117cec18610000000b3f685b110000000ade22a4a100000005ef58a3010000000b6eb840b10000000667d54fb10000000617e64341000000025fbd0e010000000667d54fb1000000025fbd0e0100000002c020cb61000000000000000,0x2000020100,6⟩,
  ⟨⟨[0,0,1,1,5,5,23,23],⟨[0,1],[]⟩⟩,[(9311,.height 5),(9311,.height 6),(9311,.height 7),(44206,.vote 1 2),(4495,.vote 3 4),(4062,.vote 6 7),(9253,.both 1 2),(10050,.both 3 4)],0x10000001077a8e2b10000000e89cfdd61000000141d8221d10000000e9f0902b10000000e58daf6410000000a0bc048010000000e61d6e1c10000000a0bcb26810000001653b8a6210000000fd3bf87310000000f67d37e610000000a0bd4ac010000000ecb87eb510000000a6058c7c10000000a2f63e0a100000005e240b5410000000ffbcb58910000000a8aa91de10000000a2f6d662100000005e245780100000009dc56a6e10000000533f30101000000059da40a910000000214c79a0100000009dc56a6e10000000533f30101000000059da40a910000000214c79a01000000059da40a910000000214c79a010000000269553b41000000000000000,0x2000000100,6⟩,
  ⟨⟨[0,0,1,1,5,5,23,29],⟨[0,1],[]⟩⟩,[(8300,.height 5),(8300,.height 6),(8300,.height 7),(28934,.vote 1 2),(22759,.vote 3 4),(5587,.vote 6 7),(16600,.both 1 2),(1220,.both 3 4)],0x10000000d952db0c10000000ccd2fb7810000001747b873c10000000f0a269c61000000107debb8010000000aa74f9a01000000138225a0610000000b746e5e410000001233cb21010000000aef76b84100000010658241810000000946a6280100000011b314d9210000000aeb29ab810000000df064f8e1000000072b0a8e810000000d10354f4100000007142259010000000b6764bf010000000590ca18010000000686877e4100000004a3531401000000031355aa8100000001daee08010000000ad4b8298100000004a353140100000006c411ab0100000001daee080100000001daee0801000000000000000,0x1000000006,7⟩,
  ⟨⟨[0,0,1,1,5,5,23,31],⟨[0,1],[]⟩⟩,[(7670,.height 5),(7670,.height 6),(7670,.height 7),(60076,.vote 1 2),(2598,.vote 3 4),(6579,.vote 6 7),(7738,.both 3 4)],0x10000001132087c610000000eaffbcf810000000dc5aa64010000000c75577a710000000dda3e97610000000a705fa7610000000a1c08b21100000008cbb5c8810000000ff425ce410000000cecf908010000000adb94440100000008926794010000000a4077fc5100000008f02512c100000006919e8fd100000005414ba6410000000b0663d6c1000000089db2b1a100000006db8610010000000524a48c0100000007e178a8a1000000044933ca01000000046da3144100000001b6e18401000000044933ca0100000001b6e1840100000001b6e18401000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,5,23,37],⟨[0,1],[]⟩⟩,[(933,.height 3),(17838,.height 6),(12742,.height 7),(45011,.vote 1 2),(7380,.both 1 2),(11000,.both 3 4),(5096,.successor 4)],0x100000014957f61c10000001209b2848100000019a56f6121000000137631e50100000010f5f2ac010000000c577ec30100000011d47dafb10000000c577c200100000015870a70c10000000faa07fe410000000e9649fa81000000097e57f801000000152b335b410000000faa1a4dc10000000e4b3f0501000000097e608381000000127ff7b0c10000000cd0ebc5810000000b8f390f41000000071ec1fa01000000097e4cfb810000000445a79601000000071eb8d24100000002d91a64010000000e4b3233c1000000097e55870100000007e8e5f6610000000445aee9010000000b8f2e12c1000000071eb8d241000000060aface8100000002d91a640100000002d9131101000000000000000,0x1000400000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,5,5,23,39],⟨[0,1],[]⟩⟩,[(11743,.height 6),(15797,.height 7),(44114,.vote 1 2),(5244,.both 1 2),(10939,.both 3 4),(8108,.nested 4 5),(4054,.successor 5)],0x100000012fb6b52c1000000109f8e567100000017228f602100000011ef976c010000000f41bbe8110000000b5fb52f110000000feab956010000000b5fbd988100000013676549910000000e6fab9c510000000d0f13f10100000008bfccac0100000013676603310000000e6fac37010000000d0f1447a100000008bfccf43100000010d6082bb10000000bcfbb11d10000000a71e88481000000068fd9810100000008bfcd08d100000003efe8e701000000068fd9ce51000000029ff09a0100000008bfcd510100000003efe924e1000000068fd9ce51000000029ff09a01000000029ff0d7e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,45],⟨[0,1],[]⟩⟩,[(15023,.height 6),(15023,.height 7),(39683,.vote 1 2),(7661,.vote 3 4),(7585,.vote 4 5),(15023,.wait 1 2 1)],0x10000001425bcdc010000001277ed1f010000001b4e9b2ad1000000135ba9e70100000016242e8d410000000f1c4da501000000170f3ee8d10000000f1c4da50100000014765ed0410000000d6e7de80100000012c88f13410000000b3168ec01000000176b0a05610000000f1c4da50100000012dcb790510000000b3168ec0100000012c88f13410000000b3168ec010000000f7a5feca100000008650eb10100000006b73ef40100000005096f370100000005096f3701000000035b9f7a010000000b4e90bdd100000005096f370100000008b5b0a541000000035b9f7a01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,47],⟨[0,1],[]⟩⟩,[(13905,.height 6),(13905,.height 7),(43348,.vote 1 2),(5029,.vote 3 4),(9910,.vote 4 5),(13905,.wait 1 2 1)],0x100000012a5e72401000000111813e10100000018956607310000001139e51b01000000147e5c32c10000000dfc6d5b010000001557ee47310000000dfc6d5b0100000012f088efc10000000c6e9a18010000001162b5acc10000000a5c2b14010000001557ee47310000000dfc6d5b010000001162b5acc10000000a5c2b14010000001162b5acc10000000a5c2b14010000000e470f26c100000007c5204f0100000006374d0c0100000004a979c90100000004a979c901000000031ba6860100000004a979c901000000031ba68601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,53],⟨[0,1],[]⟩⟩,[(16023,.height 6),(16023,.height 7),(51843,.vote 1 2),(1184,.both 1 2),(14926,.both 3 4)],0x10000001812fcbe8100000014c1e533e100000016fd1afa1100000013b3c9e4010000001175c6e9210000000d983421210000000f42740bd10000000c0c8d9a8100000018cdf3b02100000013b2a4a4f10000000fe5f5a6010000000bf0250c01000000146234b9510000001118e3a3410000000c725f86810000000971a759c1000000146876eef1000000101dccf4210000000c44fea60100000008f41bc9010000000bf0266321000000055f43df0100000008f41ce6f10000000394d7ea010000000c44fffd2100000008f41ce6f100000005a7fe63010000000394d7ea010000000394d8cec1000000000000000,0x200000,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,55],⟨[0,1],[]⟩⟩,[(15337,.height 6),(15337,.height 7),(53906,.vote 1 2),(1133,.both 1 2),(14287,.both 3 4)],0x1000000170b2ae9f100000013de6b37b100000016011e23b100000012dbd8420100000010b66b48710000000d0337a0310000000eace322010000000b887d994100000017be11c9e100000012dac0b3f10000000f68e96bc10000000b6d4cf4010000001382c55bd1000000105d7f7a210000000c115f93e1000000090a24d161000000147225a7a10000000f6d29f6910000000c452956210000000891f9b7010000000b6d4f0791000000052462a1010000000891fb71f1000000036d9716010000000891fb71f1000000036d971601000000036d987861000000000000000,0x1000000,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,61],⟨[0,1],[]⟩⟩,[(16059,.height 6),(16059,.height 7),(45720,.vote 1 2),(4923,.vote 3 4),(16059,.both 1 2),(1180,.both 3 4)],0x100000015260288d1000000137ecf2d810000001c9e63fd910000001415e8a7610000001710c4e7e10000000f9f6760210000001840d339b10000000f801b190100000016944993010000000efeb32a6100000014018200e10000000bf702dc010000001a7685f0e100000010e31bca8100000014e5202da10000000c519ab48100000014b6b70aa10000000c4b9313c10000001075dc6d3100000008f942250100000007886908e100000005625ae30100000005aad680810000000396e74201000000093ccc3ae10000000396e74201000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,63],⟨[0,1],[]⟩⟩,[(15176,.height 6),(15176,.height 7),(53526,.vote 1 2),(12886,.both 1 2),(3237,.both 3 4)],0x1000000145c7c8d91000000128aaf3e8100000019e7654a31000000124427314100000014f0aa2cf10000000e74be1b7100000015aefcfcd10000000e1eee69c1000000163039ef110000000f1be2a9e1000000125b3cb3c10000000b4e97a001000000173c768c710000000f354d6921000000124a9c4cd10000000b33b6902100000013b913f3e10000000c369174d10000000ef6dc03c1000000087af1b80100000007c14d0d21000000051691080100000005dd672c21000000036460b001000000036460b001000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,87],⟨[0,1],[]⟩⟩,[(12057,.height 5),(15526,.height 7),(46119,.vote 1 2),(27,.vote 3 4),(4635,.both 1 2),(11231,.both 3 4),(6937,.successor 4),(3469,.successor 6)],0x1000000129abe3191000000102b8f2ab10000001461ce40a1000000102b8090610000000e96646c310000000ac7bc88710000000e310b22410000000ac7b62fc100000011031ba8210000000ed2983b710000000b743242c100000008fbc1cb010000000e310195c10000000ac7ae8c2100000007ef1bb3d10000000563dec1610000000b742a9f2100000008fbb6559100000005ba1ccae1000000040aeaf7010000000c20897d9100000006bcc4870100000006bcbafa7100000002b1e8360100000006bcbafa7100000002b1e8360100000002b1e09261000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,95],⟨[0,1],[]⟩⟩,[(26626,.height 7),(43821,.vote 1 2),(11988,.wait 1 2 1),(1394,.successor 4),(13382,.wait 5 6 5),(2788,.successor 6)],0x100000011bae5434100000010181959410000001636235ae1000000101813b88100000014517596410000000e1d907f41000000143b9a80e10000000e1d8ade8100000013f7cc1ae10000000ea12646810000001160a134410000000c46dcf5c10000000f1e809cd1000000098cef52010000000cb730ffc100000007926678010000000c3e2af981000000081601e00100000009e12be30100000005ef9a8e010000000ead0785c10000000abff6882100000007fe082e01000000055405740100000003458c9281000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,5,5,23,119],⟨[0,1],[]⟩⟩,[(5052,.height 3),(29407,.height 7),(53145,.vote 1 2),(439,.successor 2),(11958,.both 3 4)],0x10000001b25135b610000001770e6c941000000180a22e04100000015713338e100000013714a29810000000f71bae981000000100ae9a0c10000000d71f9f9610000001b00ffbac1000000169bb0c551000000106eb481010000000d255d3401000000156e9c463100000012c3c1cd410000000d56445cb10000000aab69e3c1000000169bb0c551000000120c55b4a10000000d255d340100000009dc05e701000000120c55b4a100000009dc05e7010000000d36de08310000000692ae9a0100000003ff9c9fc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,5,23,127],⟨[0,1],[]⟩⟩,[(30916,.height 7),(69084,.vote 1 2)],0x10000001ba41c6001000000182f98d401000000182f98d40100000014bb1548010000001ba41c600100000014bb15480100000014bb154801000000114691bc0100000014bb154801000000114691bc01000000114691bc010000000dd20e300100000014bb154801000000114691bc01000000114691bc010000000dd20e3001000000114691bc010000000dd20e30010000000dd20e30010000000a5d8aa4010000000dd20e30010000000a5d8aa4010000000a5d8aa40100000006e9071801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,5,29,2],⟨[0,1],[]⟩⟩,[(6417,.height 5),(6417,.height 6),(6417,.height 7),(42174,.vote 1 2),(32929,.vote 6 7),(5646,.both 1 2)],0x10000000d50a53cc10000000bd746a7210000000ef5f6d7f10000000aefc68dc10000000e8dfe25410000000a10f36dc10000000d0233405100000009157f26010000000d0233405100000009157f26010000000aa351fe21000000072beb1e010000000acc201711000000072beb1e0100000008f6f0772100000005bcbc180100000008f6f0772100000005bcbc180100000007127436f1000000044d8d1201000000065c8f4be10000000395f58f010000000381966fc1000000016f2f060100000006c25fef61000000060098dcc100000005bcbc1801000000050bced8c100000004c7f2140100000004c7f214010000000395f58f0100000002de5e0c010000000226c689010000000226c68901000000016f2f0601000000016f2f0601000000000000000,0x40000000600000000000060000000100000c0000000002,6⟩,
  ⟨⟨[0,0,1,1,5,5,29,3],⟨[0,1],[]⟩⟩,[(6807,.height 5),(6807,.height 6),(6807,.height 7),(40529,.vote 1 2),(31704,.vote 6 7),(7347,.both 1 2)],0x10000000da44d78d10000000c3db3bf410000001046fe92110000000b99ef58410000000f33e0ffa10000000a6594cfe10000000e5e8f8a8100000009a2d4ca010000000e5e8f8a8100000009a2d4ca010000000bc5f1ec51000000079b7f92010000000c061501c1000000079b7f920100000009ff875b510000000615ffa80100000009ff875b510000000615ffa80100000007e8bf0b1100000004907fbe010000000720d8b8b100000003cdbfc901000000040b8c29e100000001857fea010000000615ffb8e10000000615ffa8010000000512551ce10000000512550c010000000512550c0100000003cdbfc901000000030affd40100000002483fdf0100000002483fdf0100000001857fea0100000001857fea01000000000000000,0x400000006000000000180000000400180000002,6⟩,
  ⟨⟨[0,0,1,1,5,5,29,5],⟨[0,1],[]⟩⟩,[(12777,.height 5),(22999,.height 7),(8166,.vote 1 2),(22837,.vote 6 7),(22999,.wait 1 2 1),(10222,.nested 6 7)],0x100000014f17b10010000001383ed8501000000217225e75100000015c6bfece1000000192362194100000010a8d26f010000001e970727d1000000121663a3810000001e970727d1000000121663a3810000001991dc5ee10000000e479095c1000000199d4827410000000e47961401000000163ce9e0e10000000b6c775481000000163ce9e0e10000000b6c77548100000011bd007391000000089158950100000011008020610000000723c3b7010000000a993394d100000002db1b160100000014982c04510000000b6c825101000000132a9acfd10000000985126181000000132a9acfd1000000098512618100000011008b1ce10000000723ccdec10000000e30dbcf4100000005b644d2010000000cc34a9ac10000000448b39d810000000cc34a9ac10000000448b39d810000000a993cbc9100000002db2269010000000a993394d100000002db1b1601000000059f749441000000000000000,0x400002,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,7],⟨[0,1],[]⟩⟩,[(8189,.height 5),(8189,.height 6),(8189,.height 7),(28724,.vote 1 2),(30329,.vote 6 7),(16378,.both 1 2)],0x10000000dbb92a8610000000cf3b9668100000015d7e591510000000df4e8eac100000010f9c06fc10000000af241314100000014035183510000000b97a9ae0100000014035183510000000b97a9ae0100000010e086cd610000000926e4460100000010be1608410000000926e446010000000ebdda126100000007525038010000000ebdda126100000007525038010000000bc6b74451000000057dbc2a010000000aafa370a1000000049372230100000006ace7bb4100000001d4940e0100000007525038010000000619ed84010000000619ed8401000000049372230100000003a9281c0100000002bede150100000002bede150100000001d4940e0100000001d4940e01000000000000000,0x200000001800000200100002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,5,5,29,9],⟨[0,1],[]⟩⟩,[(9740,.height 5),(17533,.height 7),(34336,.vote 1 2),(20086,.vote 6 7),(10513,.both 1 2),(7792,.nested 6 7)],0x1000000129218b3a100000010c8b24271000000161838a7810000000ff996d08100000015c10df9e10000000ee09620a1000000148fd065510000000dc9e93a0100000013fb3185510000000d47de360100000010d8cb8f710000000ae2c7870100000010945e9cd10000000a5779e8010000000e4e947b7100000008b573bf010000000dcc8977710000000845fc97010000000b51563d81000000068818a4010000000a50ba3e71000000057163c38100000005dff27a01000000022d626e010000000bf4d30ae10000000741bd9fa10000000c67db82810000000741c1f0010000000a50a44571000000057151740100000007c66d31710000000343fdac0100000005dfe02a81000000022d53c80100000005dfe02a81000000022d53c8010000000285c5f3a1000000000000000,0x40000a00000002,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,11],⟨[0,1],[]⟩⟩,[(6858,.height 5),(6858,.height 6),(6858,.height 7),(54619,.vote 1 2),(24806,.vote 6 7)],0x1000000105fbc9b110000000e131c21110000000c74653f810000000bb02fc181000000109b31aa010000000c01f0b6010000000a7985ba0100000009b5503c010000000a7985ba0100000009b5503c01000000086e4c6a0100000007aa16ec01000000086e4c6a0100000007aa16ec0100000006e5e16e010000000621abf00100000006e5e16e010000000621abf001000000055d767201000000049940f401000000051c0f480100000003d50b7601000000024ca07a0100000001886afc0100000006a47a4401000000051c0f480100000003d50b7601000000024ca07a0100000001886afc0100000001886afc01000000000000000,0x80001800002002002,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,13],⟨[0,1],[]⟩⟩,[(10193,.height 5),(18347,.height 7),(27465,.vote 1 2),(21154,.vote 6 7),(14687,.both 1 2),(8154,.nested 6 7)],0x1000000120fc3eb7100000010a24ff8a10000001839e1c8b100000010b786039100000015360c88210000000e59704f6100000017107c52210000000e6dda3881000000160fcf21f10000000de5c4930100000012f4b1eb110000000b6434764100000012725e4fa10000000ad260eb41000000104c3ab311000000091cf31b810000000fc4250d9100000008a84e44810000000cf2da31b100000006d5b73f010000000c1efe559100000005b21ecf010000000740c48a7100000002473f86010000000e166d237100000007981ba6810000000c1ef3591100000005b215a74100000009383701e1000000036ad44c810000000740bb62b100000002473833010000000740c48a7100000002473f860100000003862a8261000000000000000,0x8000c00002002,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,15],⟨[0,1],[]⟩⟩,[(7718,.height 5),(7718,.height 6),(7718,.height 7),(57164,.vote 1 2),(18961,.vote 6 7),(720,.both 1 2)],0x1000000122be543410000000fab9156410000000e9f0473810000000d2768e28100000012902efc010000000d5d3eac010000000c4e77ec010000000aecf964010000000c4e77ec010000000aecf9640100000009eb84b30100000008a02334010000000a01a1bc0100000008a02334010000000831e40f0100000006e68290010000000831e40f0100000006e68290010000000662266201000000052ce1ec0100000005f3b08d010000000450119a0100000002c2ab080100000001b9a0a40100000005c01778010000000450119a01000000029670f60100000001b9a0a40100000001b9a0a401000000000000000,0x2002000802002,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,21],⟨[0,1],[]⟩⟩,[(10737,.height 5),(10737,.height 6),(10737,.height 7),(15951,.vote 1 2),(19031,.vote 3 4),(9753,.vote 6 7),(21475,.both 1 2),(1578,.both 3 4)],0x1000000119202b4f1000000108f5404810000001e1dafd17100000013749f597100000015558649210000000dc80e2561000000196c5e2f310000000ed172c1a10000001b2fd65b310000000fa4224da10000001620f259510000000bffe15e0100000016e58f99010000000e1fdf50c100000012e61195610000000945d8d44100000013c54299f100000009fa6f4c410000000f70d19d91000000073320d2010000000eedd1875100000005fff0af010000000970e0ee91000000026660460100000011965543310000000871017ba10000000eedd1875100000005fff0af010000000be8ed906100000003fa7e9d410000000970e0ee9100000002666046010000000970e0ee91000000026660460100000005272078e1000000000000000,0xc000002,6⟩,
  ⟨⟨[0,0,1,1,5,5,29,23],⟨[0,1],[]⟩⟩,[(8793,.height 5),(8793,.height 6),(8793,.height 7),(47833,.vote 1 2),(9951,.vote 6 7),(7358,.both 1 2),(8479,.both 3 4)],0x100000011290d14e10000000f2a28a671000000131a7f82d10000000e5e293e610000000ee54cd0d10000000aa729a7510000000e081673610000000a3ef3c6c1000000146103e1510000000ed2301f710000000e70cc2b2100000009d3b28e010000000e1e3430d10000000a2cd90ef10000000a0bc95581000000061b0bbe610000000e8570759100000009e563f2610000000993bd807100000005e56b2201000000089c6f2ee100000004e9d9470100000004b6aed5c100000001f723b60100000008ecc4fd7100000004e9d9470100000004fb8aab6100000001f723b60100000001f723b601000000000000000,0x80080000002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,5,5,29,29],⟨[0,1],[]⟩⟩,[(9424,.height 5),(9424,.height 6),(9424,.height 7),(54943,.vote 1 2),(5036,.vote 6 7),(11748,.both 1 2)],0x1000000123ec7d551000000107ebabe9100000016cc905d210000001002b0a60100000014a6cb71810000000df23d9c81000000148e43f0610000000d38308a01000000148e43f0610000000d38308a0100000010d60586610000000a52ba1601000000114eedac610000000a52ba16010000000e68ce3bc100000008377b36010000000e68ce3bc100000008377b36010000000b644f71c1000000061c3c56010000000a8c304bc100000005441d3001000000062819a721000000021b3ee0010000000a8c304bc100000005441d3001000000062819a721000000021b3ee001000000062819a721000000021b3ee00100000002d1a27281000000000000000,0x80006,6⟩,
  ⟨⟨[0,0,1,1,5,5,29,31],⟨[0,1],[]⟩⟩,[(8172,.height 5),(8172,.height 6),(8172,.height 7),(70667,.vote 1 2),(4819,.vote 6 7)],0x10000001382e0be2100000010c57832210000000ed74ba1010000000ded7e1d0100000013c23790810000000e476678810000000c7b4e0c010000000b89fdec810000000c7b4e0c010000000b89fdec810000000a0bd4ac01000000090708c1810000000a0bd4ac01000000090708c181000000083839a40100000007336db981000000083839a40100000007336db98100000006649e9c01000000055fd2b1810000000616af7001000000049103940100000002bd688c0100000001d39b0801000000049103940100000001d39b080100000001d39b0801000000000000000,0x1006,6⟩,
  ⟨⟨[0,0,1,1,5,5,29,37],⟨[0,1],[]⟩⟩,[(19150,.height 6),(19150,.height 7),(36120,.vote 1 2),(6430,.vote 6 7),(19150,.wait 1 2 1)],0x100000018f8008a0100000016d41dc0010000002225b9e8c1000000178abeae010000001c394cce810000001342f91a010000001dd9f2f0c10000001342f91a010000001dd9f2f0c10000001342f91a01000000180b395da10000000efb3386010000001c570055a10000001345fa25010000001a331d8ba10000000fb4800c010000001a331d8ba10000000fb4800c0100000014f11803c10000000bc76009010000000edebf6ac1000000066ba85e010000000b33e8a1a10000000447c594010000001185dedc81000000088f8b28010000000edebf6ac1000000066ba85e010000000edebf6ac1000000066ba85e010000000b33e8a1a10000000447c5940100000004ae8e2081000000000000000,0x800002,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,39],⟨[0,1],[]⟩⟩,[(16427,.height 6),(16427,.height 7),(23923,.vote 1 2),(26797,.vote 4 5),(16427,.wait 1 2 1)],0x1000000156b1a510100000013951f60010000001e6f7931710000001431c85b010000001835e952410000001085d27901000000199b50d2e10000001085d279010000001936f190110000000fe9297e01000000149ffe35910000000c3d339c01000000165fee61410000000eafd788010000001489f370410000000c3d339c010000001489f370410000000c3d339c0100000010ecaf6721000000092de6b5010000000c5d14f9110000000581f0d301000000098611ca4100000003abf5e2010000000757ebc4010000000581f0d3010000000581f0d30100000003abf5e201000000000000000,0x4000,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,45],⟨[0,1],[]⟩⟩,[(19640,.height 6),(19640,.height 7),(36810,.vote 1 2),(4270,.vote 4 5),(19640,.wait 1 2 1)],0x1000000199b8ea8010000001769a7000100000024636d99810000001824f438010000001cee1fc10100000013bd174f010000001e9d7cb30100000013bd174f010000001e9d7cb3010000001350c3600100000018a8b87e810000000ea20860010000001e9d7cb3010000001350c3600100000018a8b87e810000000ea20860010000001a82db25810000000f5d559801000000145f43a3010000000af98648010000000f40271b010000000695b6f8010000000b7d4a8e810000000463cf50010000000f40271b010000000695b6f8010000000b7d4a8e810000000463cf500100000004cd392201000000000000000,0x40002,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,47],⟨[0,1],[]⟩⟩,[(17215,.height 6),(17215,.height 7),(44200,.vote 1 2),(4156,.vote 4 5),(17215,.wait 1 2 1)],0x10000001672204d01000000148599e0010000001fe53a97b10000001529c6af01000000195f3959410000001150b9d5010000001ad5c5df610000001150b9d5010000001ad5c5df6100000010ee388c01000000159d45f3510000000cd3802c010000001a6c9603d100000010ee388c0100000015862c7f410000000cd3802c0100000016d2a5e0c10000000d77acfb0100000011bc85f2a1000000099ea021010000000cf4e908d100000005c593470100000009fb05f14100000003d90cda0100000005c593470100000003d90cda01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,53],⟨[0,1],[]⟩⟩,[(20585,.height 6),(20585,.height 7),(38245,.vote 1 2),(20585,.wait 1 2 1)],0x10000001a82d9bbb10000001835e8b0b10000002623a66cd100000018bb1f36410000001de0f005c1000000143eaf9401000000201698a9a1000000143eaf9401000000201698a9a100000013f0290a0100000019d876d0310000000f5646f401000000201698a9a1000000143eaf94010000001bc969bb51000000101a974d0100000019d876d0310000000f5646f401000000155a33cba10000000b80b537010000000ffc015ca100000006e6d321010000000c0ad08e310000000499e216010000000ffc015ca100000006e6d321010000000c0ad08e310000000499e2160100000005085e5bc1000000000000000,0x2,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,5,5,29,55],⟨[0,1],[]⟩⟩,[(18240,.height 6),(18240,.height 7),(45279,.vote 1 2),(18240,.wait 1 2 1)],0x1000000177db4edb10000001573db2db1000000213075480100000015e9e4d0010000001a7996300100000011f04900010000001c6ece880100000011f04900010000001bff5b5c0100000011aab4800100000016e6bafc010000000d970100010000001bff5b5c0100000011f0490001000000182e8690010000000e44f4400100000016ce4170010000000d9701000100000012cadef8010000000a3140c0010000000dba671c01000000061d8d40010000000a9326f0010000000413b38001000000061d8d40010000000413b38001000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,61],⟨[0,1],[]⟩⟩,[(20903,.height 6),(20903,.height 7),(37292,.vote 1 2),(20903,.wait 1 2 1)],0x10000001b0cab5b9100000018b6a1369100000026ba7af831000000195d006d210000001e57197641000000148ebfac0100000020957f2061000000148ebfac0100000020957f2061000000148ebfac010000001a3ead1ad10000000f92ee4c01000000228427b48100000015065b4d010000001c374d51b1000000105a4703010000001c374d51b1000000105a47030100000015aea51e610000000bae32b901000000103b381d6100000007021e6f010000000c3a703cd100000004ac144a010000000c3a703cd100000004ac144a01000000051c458041000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,63],⟨[0,1],[]⟩⟩,[(18873,.height 6),(18873,.height 7),(43380,.vote 1 2),(18873,.wait 1 2 1)],0x1000000186c2dab21000000165037b02100000022f7a215d100000016e66ea5210000001b64cbb1c1000000128fa7d4010000001d6b68fba1000000128fa7d4010000001d6b68fba1000000128fa7d40100000017b230b7310000000e0fbd34010000001e7b0158b100000012fba5d30100000019055c7ed10000000ec3b9dd0100000019055c7ed10000000ec3b9dd010000001371d3c2610000000a8bcde7010000000e345dcdb10000000653e1f1010000000af119d8c10000000437ebf6010000000437ebf601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,93],⟨[0,1],[]⟩⟩,[(35453,.height 7),(30643,.vote 1 2),(16952,.wait 1 2 1),(16523,.wait 5 6 5),(429,.slope 5 6)],0x100000016923425a10000001480e2c6a10000001cc92233110000001480e90e410000001ab730e7a1000000126f9167a10000001ab7d0d411000000126f97af410000001ab7d0d411000000126f97af4100000018a67f751100000010269d38e100000014833683010000000c3b9703010000001271e524010000000a2a45a4010000001271e524010000000a2a45a4010000001052fb0a010000000818f44501000000184e76abe10000000f1326f2110000000f1607c40100000007eca30e010000000a599713110000000422af4d410000000424fcc201000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,95],⟨[0,1],[]⟩⟩,[(3432,.height 5),(30488,.height 7),(36804,.vote 1 2),(16354,.wait 1 2 1),(12922,.wait 5 6 5)],0x10000001513606ec1000000131ccf34c10000001b0e1d1f41000000131ccfd1810000001912efc24100000011263dfac100000019178be54100000011263e978100000019178be54100000011263e97810000001720faab410000000f03641641000000132f3b77810000000b4289b0010000001138aa3d81000000094bf876010000001138aa3d81000000094bf876010000000f044565610000000755673c01000000170c2e43010000000d6d188ce10000000e385dab8100000006d089900100000003ed23ad81000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,29,125],⟨[0,1],[]⟩⟩,[(12875,.height 0),(36861,.height 7),(15166,.vote 1 2),(23987,.both 1 2),(11112,.successor 2)],0x10000001b4fbd00b1000000186f0e052100000021475b3de100000015c48eb5010000002080a9d8a100000014fddca8e10000001d9ff93be1000000121d2cb3010000002297a41be100000014990223010000001da3dbfc41000000107a681c010000002297a41be100000014990223010000001da3dbfc41000000107a681c010000001da3dbfc41000000107a681c0100000017bd044f510000000c5bce150100000017bd044f510000000c5bce1501000000117e4a7711000000083d340e0100000005c16deae1000000000000000,0x2,4⟩,
  ⟨⟨[0,0,1,1,5,5,29,127],⟨[0,1],[]⟩⟩,[(37120,.height 7),(62880,.vote 1 2)],0x100000021301800010000001d0a1500010000001d0a15000100000018e4120001000000213018000100000018e412000100000018e412000100000014be0f000100000018e412000100000014be0f000100000014be0f000100000010980c000100000018e412000100000014be0f000100000014be0f000100000010980c000100000014be0f000100000010980c000100000010980c00010000000c7209000100000010980c00010000000c720900010000000c72090001000000084c060001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,5,31,2],⟨[0,1],[]⟩⟩,[(1230,.height 5),(16922,.height 7),(34056,.vote 1 2),(26039,.vote 6 7),(6549,.both 1 2),(5194,.wait 5 6 5),(9885,.nested 6 7),(125,.slope 5 6)],0x10000000e46e3ffa10000000cc1fea2f10000000fb78945d10000000bf9c4c0310000000f1ad5b1610000000ad51529210000000d70c656b100000009f02de0010000000d70c656b100000009f02de0010000000b2088351100000007d45255410000000af74f0db100000007dd54990100000009236c3d41000000064aa9b64100000009236c3d41000000064aa9b641000000074f896ce100000004b7fed38100000003ee97efe10000000192a90e010000000721c709d10000000666363421000000064aa372010000000553c57821000000053832b601000000053832b60100000003e5abb2410000000325596f01000000025c031341000000025c0313410000000192acb78100000001929d4b81000000000000000,0x1000002000020000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,5,5,31,3],⟨[0,1],[]⟩⟩,[(1349,.height 5),(17275,.height 7),(33155,.vote 1 2),(25529,.vote 6 7),(7254,.both 1 2),(5214,.wait 5 6 5),(10065,.nested 6 7),(158,.slope 5 6)],0x10000000ddf02e7f10000000cf0f526910000001053dee1610000000c440569b10000000f6239fd410000000afb894dc10000000df593d5610000000a2d453d810000000df593d5610000000a2d453d810000000b8d246c21000000080372b6810000000b6fa80821000000080eb633010000000987b79bd100000006722c75410000000987b79bd100000006722c7541000000079fc72f8100000004d5a2b7810000000407676d21000000019c8f3c010000000672197f4100000006721d0d01000000055793fbc10000000557978981000000055797898100000003fc0ca0810000000339087f01000000026ac65f41000000026ac65f41000000019c843f81000000019c904e81000000000000000,0x8000010001000000,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,5],⟨[0,1],[]⟩⟩,[(8668,.height 5),(23306,.height 7),(10068,.vote 1 2),(22977,.vote 6 7),(20343,.wait 1 2 1),(11675,.nested 6 7),(2963,.slope 5 6)],0x1000000128341830100000011367d86010000001e43a41e910000001368ad0c71000000162fb672410000000e9cf58c010000001a8eeee0010000000fe9b7b4410000001a8eeee0010000000fe9b7b44100000015840ef7010000000c2bb527a1000000170efc16a10000000cffa08f01000000133727b6510000000a661a69c1000000133727b6510000000a661a69c10000000f5f53560100000007cc944481000000067fd3f101000000029987fa010000001290c039910000000a4f5121710000001143fe1151000000081d1fc6410000001143fe1151000000081d1fc6410000000db777090100000005abe136a10000000cc5c5ddc1000000053308a1010000000b6a8fc85100000003e64678c10000000b6a8fc85100000003e64678c100000008df7f65010000000299845081000000029987fa01000000000000000,0x6001002000,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,7],⟨[0,1],[]⟩⟩,[(8028,.height 5),(14451,.height 7),(31092,.vote 1 2),(25556,.vote 6 7),(14451,.wait 1 2 1),(6422,.nested 6 7)],0x10000000d28c9ab010000000c431ad701000000149106bfd10000000daecc00e10000000fcb8f6c410000000a77bd2f01000000123ee45ef10000000b5d6fac81000000123ee45ef10000000b5d6fac810000000f11749c2100000008f8efbf410000000f8734abe100000008f8f194010000000cf0adb951000000072d9042810000000cf0adb951000000072d9042810000000a5a26c6c100000005622ef101000000047c7c738100000001cb6c4e01000000072d60a70100000005fb2ac28100000005fb2ac281000000047c60fc410000000396acaa0100000002b1017f8100000002b1017f8100000001cb56550100000001cb5da801000000000000000,0x100010002000008008002,6⟩,
  ⟨⟨[0,0,1,1,5,5,31,9],⟨[0,1],[]⟩⟩,[(8608,.height 5),(15495,.height 7),(43127,.vote 1 2),(18751,.vote 6 7),(7132,.both 1 2),(6887,.nested 6 7)],0x1000000112ddb28d10000000f574f369100000012e0f547c10000000e1e33d311000000139a07cf810000000d9856180100000011219491910000000c2f95e4410000001093f575010000000bbca574010000000e2eb13001000000099ed27ba10000000d88c9a3c10000000923b489e10000000bc277f7e100000007b2477ac10000000b4751c8c1000000074fc2884100000009685ee04100000005c5b43c8100000004cf62600100000001ec8dc0010000000af189ef8100000006dc65f8010000000a5118a4610000000669eca441000000086907f00100000004cf701ba100000005fcceb7e100000002e2e51ac10000000498fc804100000001ec98bc8100000001ec8dc001000000000000000,0x80040004002002,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,11],⟨[0,1],[]⟩⟩,[(6703,.height 5),(12066,.height 7),(54775,.vote 1 2),(21093,.vote 6 7),(5363,.nested 6 7)],0x10000000f59c1bbc10000000d40c578c10000000ca2b861010000000afe60e1710000000fee8939810000000bbc90b3810000000afe60e171000000097d387e410000000ae6676a110000000923b749010000000923b74901000000077dcc1da10000000870bfdb01000000071dee7d61000000071dee7d6100000005fe4262c1000000070ac0844100000005b18a7e4100000005b18a7e41000000047eb06a8100000003bedf3101000000017f8c7a01000000067e25088100000004fe93104100000003beececa1000000023f6331c1000000017f977681000000017f8c7a01000000000000000,0x800010000200002002002,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,13],⟨[0,1],[]⟩⟩,[(9004,.height 5),(16207,.height 7),(39409,.vote 1 2),(18147,.vote 6 7),(10029,.both 1 2),(7203,.nested 6 7)],0x100000011004a2f310000000f6304cec100000014845d5fc10000000ec4587a7100000013400529610000000d4913c12100000012ce06ec010000000cbefd51410000001239e84c110000000c46c6c8010000000f8db4d2910000000a100c14210000000f14bf4731000000098f3c9d610000000d12171661000000080cd4a1c10000000c914a5ec100000007a5ca75410000000a74dfa2e100000006099fee81000000050808540100000002033688010000000b8faa86e100000006b559b9410000000984113a91000000050803c0210000000708737e610000000304cc4dc1000000056cd74ee1000000020332de810000000203368801000000000000000,0x8004004002002002,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,5,5,31,15],⟨[0,1],[]⟩⟩,[(7248,.height 5),(13047,.height 7),(56217,.vote 1 2),(16964,.vote 6 7),(725,.both 1 2),(5799,.nested 6 7)],0x1000000104c01bdc10000000e1da111d10000000e08c1edd10000000be333111100000010c6d868610000000c377536210000000c233791210000000a42ba04410000000c094b235100000009e1f204010000000a15e6d3d10000000819b91ba100000009633a0b3100000007b20fa1e100000007e9ba8081000000067afffac100000007d4fd5be100000006280b68410000000654941a6100000004dc3e9c81000000040cd5b001000000019ebbe0010000000566866441000000040ce36ba1000000026e2a4ac1000000019ec6dc81000000019ebbe001000000000000000,0x40008002002002,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,21],⟨[0,1],[]⟩⟩,[(9463,.height 5),(9463,.height 6),(9463,.height 7),(44477,.vote 1 2),(7466,.vote 6 7),(10113,.both 1 2),(9556,.both 3 4)],0x10000001111b55d710000000f30305b81000000153c7e43b10000000f5e6662610000000f52673ca10000000ac7b4af610000000f892afbc10000000ad91f570100000016e989dc4100000010122ce941000000103a179a910000000a9362d2010000000fc20e91e10000000af7dc3b410000000b22a0d4a1000000067b4cc0810000001079a000a10000000ac0e5b0810000000ae31c91a100000006586e7e010000000549b16901000000021d7a2a010000000f825e494100000009b9be6b4100000009e1a91c910000000549b169010000000a213182a1000000057734478100000005996b28a1000000021d7a2a01000000021d7a2a01000000000000000,0x80000002,6⟩,
  ⟨⟨[0,0,1,1,5,5,31,23],⟨[0,1],[]⟩⟩,[(4534,.height 5),(114,.height 6),(9100,.height 7),(44091,.vote 1 2),(19916,.vote 3 4),(22245,.vote 6 7)],0x10000000ca2fa4c010000000b19a4f0010000000a824e4301000000097ab0e9010000000c473bf801000000093491400100000008f3fad38100000007ab3be40100000008f3fad38100000007ab3be40100000007ab3be4010000000662376001000000083664e401000000072ec78a0100000006272a3001000000051f8cd60100000006272a3001000000051f8cd601000000051f8cd6010000000417ef7c0100000003cf2dff010000000208b4c8010000000113bed20100000001107bdc010000000009c8e201000000000685ec010000000103700401000000000000000,0x800001020800200,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,29],⟨[0,1],[]⟩⟩,[(8136,.height 5),(8136,.height 6),(8136,.height 7),(65337,.vote 1 2),(10257,.vote 6 7)],0x1000000136cdfc0b100000010b28e38b1000000102f5b38010000000dddc91e0100000013b36948010000000e3ec638010000000dddc91e010000000b8474b0010000000dddc91e010000000b8474b0010000000b8474b0010000000917ba70010000000ae94620010000000917ba70010000000917ba700100000007462ec0010000000917ba700100000007462ec00100000007462ec0010000000574a31001000000048bdd380100000001d18bb001000000060fd1a001000000048bdd380100000002ba51880100000001d18bb00100000001d18bb001000000000000000,0x4000006,6⟩,
  ⟨⟨[0,0,1,1,5,5,31,31],⟨[0,1],[]⟩⟩,[(7149,.height 5),(7149,.height 6),(7149,.height 7),(68834,.vote 1 2),(9720,.vote 6 7)],0x1000000111199f1210000000eabff6c210000000e38b6f3010000000c2f26cec1000000114f94dd010000000c845fd3010000000c2f26cec10000000a1ec54e010000000c2f26cec10000000a1ec54e010000000a1ec54e0100000007fd58660100000009966a140100000007fd58660100000007fd586601000000066446b80100000007fd586601000000066446b801000000066446b80100000004cb350a0100000003feac3301000000019911ae0100000003feac3301000000019911ae01000000019911ae01000000000000000,0x10030006,6⟩,
  ⟨⟨[0,0,1,1,5,5,31,37],⟨[0,1],[]⟩⟩,[(17225,.height 6),(17225,.height 7),(35064,.vote 1 2),(13261,.vote 4 5),(17225,.wait 1 2 1)],0x1000000167576cb010000001488a720010000001f57a804a1000000152cec59010000001962ff3cc100000011534d03010000001a7083f5b100000011534d03010000001a7083f5b100000010af07ca0100000015895fe6c10000000cd5687401000000178d4c75310000000f667d580100000015a07cca310000000cd568740100000015a07cca310000000cd568740100000011bf29286100000009a00e570100000005c66f010100000003d99f56010000000fc2f0e5c100000007b33eac010000000cf6d648b100000005c66f01010000000cf6d648b100000005c66f010100000009fc81e4c100000003d99f5601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,39],⟨[0,1],[]⟩⟩,[(15372,.height 6),(15372,.height 7),(33309,.vote 1 2),(20574,.vote 4 5),(15372,.wait 1 2 1)],0x1000000140af5640100000012532980010000001bf8807b8100000012e5c2cc0100000016a7dc11010000000f762b040100000017986262410000000f762b040100000017986262410000000ee391b80100000013384449010000000b73f9f00100000014f0102d010000000dbe5f200100000013384449010000000b73f9f00100000013384449010000000b73f9f0010000000fc8ac81010000000896fb7401000000052763ac01000000036f97c80100000006df2f9001000000052763ac01000000052763ac01000000036f97c801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,45],⟨[0,1],[]⟩⟩,[(17347,.height 6),(17347,.height 7),(35179,.vote 1 2),(12780,.vote 4 5),(17347,.wait 1 2 1)],0x1000000169e2f990100000014ade260010000001f907c56e1000000155351730100000019910714410000001172b701010000001aa0747c910000001172b701010000001aa0747c91000000110f745c0100000015b06ca2410000000cecad7c010000001b0a72d1e1000000110f745c0100000015c7b36e110000000cecad7c0100000016ff72a4210000000d921c8f0100000011df56b82100000009b1821d0100000005d0e7ab0100000003e09a72010000000d0e57ed9100000005d0e7ab010000000a0e9d4c4100000003e09a7201000000000000000,0x2,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,5,5,31,47],⟨[0,1],[]⟩⟩,[(15910,.height 6),(15910,.height 7),(30163,.vote 1 2),(22108,.vote 4 5),(15910,.wait 1 2 1)],0x100000014be89120100000012f758c0010000001cf31c31c1000000138f1386010000001772d8e0810000001000b2e201000000186bca37210000001000b2e201000000186bca37210000000fa5a9380100000013e4783c810000000bda977801000000186bca37210000000fa5a9380100000013e4783c810000000bda97780100000014dd6993210000000c72523e01000000105617988100000008e3f19a01000000055590f601000000038e60a401000000055590f601000000038e60a401000000000000000,0x1000002000,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,53],⟨[0,1],[]⟩⟩,[(18038,.height 6),(18038,.height 7),(45887,.vote 1 2),(18038,.wait 1 2 1)],0x1000000173b1b8ad100000015370948d100000020d25d13c100000015abc445810000001a2e87228100000011bd6d78010000001baffb462100000011bd6d78010000001baffb462100000011789e3c01000000168d9978810000000d7079b8010000001c1e3279c100000011bd6d780100000017e9f7e1110000000e1c7fce0100000016a5cda1210000000d7079b801000000129597ba410000000a145b4a01000000060c36c60100000004082484010000000d937b7821000000060c36c6010000000a752bec810000000408248401000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,55],⟨[0,1],[]⟩⟩,[(16469,.height 6),(16469,.height 7),(50592,.vote 1 2),(16469,.wait 1 2 1)],0x10000001535cf63b1000000135ea0d4b10000001df780202100000013c934814100000017e7858ac1000000103266840100000019477287f1000000103266840100000019477287f10000000ff3938201000000149764efc10000000c4536640100000019477287f1000000103266840100000015991569f10000000ce245e901000000149764efc10000000c4536640100000010e907d1c10000000933e8cb0100000005858bad0100000003ae5d1e0100000005858bad0100000003ae5d1e01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,61],⟨[0,1],[]⟩⟩,[(18097,.height 6),(18097,.height 7),(45708,.vote 1 2),(18097,.wait 1 2 1)],0x1000000176b1ba2b10000001565593fb100000020edd8bda100000015f5630e410000001a447373c100000011cc4834010000001bc72a593100000011cc4834010000001bc72a593100000011cc48340100000016a07bf4c10000000d7bba94010000001d3a2b68910000001233d57b0100000017fdfe11a10000000e2850b50100000017fdfe11a10000000e2850b50100000012a52777610000000a1ccbef010000000611472901000000040b84c6010000000a7deda2c1000000040b84c601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,63],⟨[0,1],[]⟩⟩,[(16921,.height 6),(16921,.height 7),(49236,.vote 1 2),(16921,.wait 1 2 1)],0x100000015e586e7c1000000140169ccc10000001eca0c76a10000001488176e41000000188f7999c100000010a433540100000019f90f3cb100000010a433540100000019f90f3cb100000010a433540100000015281202c10000000c9b6cb4010000001b01d240a1000000110505f3010000001630d506b10000000d3ccbbd010000001630d506b10000000d3ccbbd01000000115fd7ccc1000000097491870100000005ac57510100000003c83a360100000003c83a3601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,95],⟨[0,1],[]⟩⟩,[(14693,.height 7),(53489,.vote 1 2),(31723,.vote 5 6),(96,.wait 5 6 5)],0x10000000ebc9a2b010000000d183b6c010000000d15be40010000000b741ea1010000000ebf594b010000000b769bcd010000000b741ea10100000009d27f02010000000b741ea10100000009d27f020100000009d27f02010000000830df630100000009cc7cda01000000082add3b01000000082add3b0100000006893d9c01000000082add3b0100000006893d9c0100000006893d9c0100000004e79dfd010000000354c1ce010000000348bd7e010000000006022801000000000000000,0x40000000,5⟩,
  ⟨⟨[0,0,1,1,5,5,31,127],⟨[0,1],[]⟩⟩,[(31777,.height 7),(68223,.vote 1 2)],0x10000001c692d980100000018dc07e50100000018dc07e501000000154ee232010000001c692d9801000000154ee23201000000154ee2320100000011c1bc7f01000000154ee2320100000011c1bc7f0100000011c1bc7f010000000e3496cc01000000154ee2320100000011c1bc7f0100000011c1bc7f010000000e3496cc0100000011c1bc7f010000000e3496cc010000000e3496cc010000000aa77119010000000aa7711901000000071a4b6601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,5,37],⟨[0,1],[]⟩⟩,[(4059,.height 3),(28662,.height 6),(1179,.vote 4 5),(15047,.both 1 2),(13527,.successor 2),(12094,.gap 3 5),(12923,.nested 4 5),(12508,.successor 5)],0x1000000125926ec91000000120225a4410000001859505ed100000010141b7321000000120224f9a10000000ac9873ce100000010141a9dd100000009467c0ac100000013db93a6b10000000c08fa78010000000c08f97811000000056a73a4010000001946252bc1000000103f6b66c1000000103f6a66d10000000906d49221000000103f59ec110000000906c6d6810000000906c60131000000039c56dc01000000103f546dd10000000906c242a10000000906c16d51000000039c5332810000000906b3b1b1000000039c483601000000039c478b61000000000000000,0x1080,4⟩,
  ⟨⟨[0,0,1,1,5,5,39],⟨[0,1],[]⟩⟩,[(29298,.height 6),(22042,.vote 1 2),(5485,.vote 4 5),(1542,.successor 2),(15420,.gap 3 5),(12336,.nested 4 5),(13878,.successor 5)],0x100000015e2db0e0100000012c8c00a01000000143fbe93010000001286931f010000000f566922010000000be4123a010000000d711fbc010000000bb7f448010000000dc95ba0010000000b7d21b00100000006e4add001000000052b825c0100000012f4ddfc010000000f828714010000000b7d21b001000000089dd944010000000b7d21b001000000089dd94401000000052b825c01000000037256e801000000089dd94401000000037256e801000000037256e801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,5,45],⟨[0,1],[]⟩⟩,[(1141,.height 0),(7176,.height 1),(38226,.height 6),(10811,.vote 1 2),(3356,.vote 4 5),(15525,.both 1 2),(19074,.nested 4 5),(4690,.successor 5)],0x1000000199b29fa9100000016f10a98a100000021999080e100000016f10cfa010000001e64c0bde100000013bc3e15a10000001e64c3fde100000013bc40770100000016f106ef210000000c48858f0100000013354e0c310000000913b90c0100000022e4a6397100000015bc7c0e810000001b3b380cb1000000100807b6c100000015bc72fe310000000b3e6b00010000001008002921000000077ef200010000000d52aadfe10000000554475f010000000554415421000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,5,5,47],⟨[0,1],[]⟩⟩,[(34769,.height 6),(11662,.vote 1 2),(13833,.vote 4 5),(9934,.wait 1 2 1),(19868,.nested 4 5),(9934,.successor 5)],0x100000018fad0c101000000163447c8010000001d67442621000000163447c8010000001b688fe181000000136dbecf010000001aa0bb2d21000000136dbecf0100000011854b8dc10000000b1a23e4010000000e2352cca100000008539aeb010000001a63acc4f10000001280e67c0100000015564577410000000de0acdd010000000e2352cca100000008539aeb010000000ac15a0b81000000058d11f201000000058d11f201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,5,53],⟨[0,1],[]⟩⟩,[(10389,.height 3),(24999,.height 6),(24797,.vote 1 2),(14544,.both 1 2),(9312,.successor 2),(5223,.gap 3 5),(7449,.nested 4 5),(3286,.successor 5)],0x1000000126a7978a1000000113f200da1000000167b19ad210000000f805f03e1000000113f2e77a10000000a446ad3a10000000f806d6de10000000885b48a6100000013e00e6e810000000c8a8ddb010000000c8aa37a0100000005ea98d10100000019810ecc81000000108f5db5c1000000108f7354c1000000095c6f8c8100000011bfb420010000000a6db129810000000a6dc32e0100000004da6d860100000008b9628881000000037d536801000000037d61d201000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,1,5,5,55],⟨[0,1],[]⟩⟩,[(27044,.height 6),(35329,.vote 1 2),(5879,.successor 2),(16462,.gap 3 5),(4703,.nested 4 5),(10583,.successor 5)],0x100000013404d33e100000010e2c41ce100000010fedfda410000000f0be0a0a10000000d34cd88e10000000986e59ae100000009a2f65bc100000007aff722210000000eb7cf53810000000c43d6d401000000075be22b810000000584ea8b01000000111103f0f10000000dcc38a84100000009004afca100000006d53e65810000000c43c5bd010000000932d622810000000584dbe50100000003ade7ee0100000003adf69401000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,5,5,61],⟨[0,1],[]⟩⟩,[(2182,.height 0),(42121,.height 6),(14535,.vote 1 2),(21366,.both 1 2),(612,.successor 2),(19184,.nested 4 5)],0x10000001a2227b2810000001791ef07610000002218dddcb100000017d1d00a010000001e3cfede4100000013fc1358c10000001e763459b1000000140862360100000017b91dc9c10000000d7838240100000013f2a54aa100000009d58ea101000000270966735100000019878c96010000001f34274ea1000000137b6bc90100000018f350daa10000000e1f464101000000122d449731000000096a2ed60100000005206e6fc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,5,63],⟨[0,1],[]⟩⟩,[(31218,.height 6),(52976,.vote 1 2),(15806,.vote 4 5)],0x10000001b1266210100000017953eab0100000017953eab0100000014181735010000001b1266210100000014181735010000001418173501000000109aefbf010000001171c54e010000000df49dd8010000000df49dd8010000000a777662010000001171c54e010000000df49dd8010000000df49dd8010000000a777662010000000df49dd8010000000a777662010000000a7776620100000006fa4eec01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,2,2],⟨[0,1],[]⟩⟩,[(10540,.height 7),(14539,.vote 1 2),(13265,.vote 4 5),(25013,.vote 5 6),(14699,.vote 6 7),(2830,.both 3 4),(5273,.both 4 5),(6339,.nested 5 6),(7502,.nested 6 7)],0x10000000bb2ada7110000000a28143bb100000007b264ceb100000008d40d1df100000009a723356100000007edf7c1610000000616f1097100000006ca831aa100000006038d816100000005c5b2c7d1000000043bb16811000000041316fd210000000517dc47b10000000365415df100000003653703310000000209892f0100000006fbaea86100000005e6f8b0110000000517df2891000000040b713f91000000036543c401000000030e49d4d100000001b29ca8e1000000030e4f6f3100000001b2a1543100000001b296f97100000000add5f40100000007f694e91100000006c2e677b100000005c5ca53f100000004dfb4f76100000004132b4aa1000000036545f1d10000000209952121000000030e5a6bb100000001b2aa7bf100000001b2a0213100000000addd470100000004e8312991000000040b715bb1000000036543db71000000027f2e7ee100000002099375a100000001b29cc05100000000adda932100000001b2a16ba100000000adde4f6100000000add606c1000000000000000,0xf358739c7500000004000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,5,7,2,3],⟨[0,1],[]⟩⟩,[(8073,.height 7),(27139,.vote 1 2),(14306,.vote 4 5),(22663,.vote 5 6),(11011,.vote 6 7),(2053,.both 3 4),(3824,.both 4 5),(4597,.nested 5 6),(6335,.both 6 7)],0x10000000861400881000000075db772d100000005d26f0311000000066720b4910000000718ac90d100000005c034f8d1000000049bb8656100000004ecd983c100000004794b2df1000000042fc82cc1000000032a89454100000002f4893d6100000003b1a8a111000000027669fe1100000002767b2191000000017a46e121000000050c334f310000000447b689b100000003b19b127100000002eedccfd100000002765eb1e10000000237698a01000000013b356ad1000000023761bff1000000013b2eed21000000013b4010a1000000007e17a06100000004e74150f1000000042fb662e10000000388caa72100000002f47b02410000000276757b71000000017a425c41000000023761bff1000000013b2eed21000000013b4010a1000000007e17a06100000002eee2cf71000000027663b19100000001cf77f5d1000000017a342121000000013b3a6a81000000007e131b81000000013b33ecd1000000007e0dea21000000007e1ba021000000000000000,0x3dd61cc7686000090000000000000018660000000000001c1c7000000000000,8⟩,
  ⟨⟨[0,0,1,1,5,7,2,5],⟨[0,1],[]⟩⟩,[(1054,.height 3),(10132,.height 7),(25933,.vote 1 2),(16106,.vote 4 5),(17712,.vote 5 6),(5015,.vote 6 7),(4866,.both 1 2),(1732,.both 3 4),(4209,.both 4 5),(5450,.nested 5 6),(7791,.both 6 7)],0x100000009558575b1000000087736ebe10000000ac456a4910000000877391c51000000088caf6a6100000006831a7be1000000087beed78100000006831c1e0100000007818a3ad1000000058909bfa1000000058cccb87100000003e846208100000004e25f0aa1000000034199b711000000034193188100000001f428c12100000004c67658c1000000043b83ef2100000004e23ce56100000002ee1f806100000003417d42b100000002ee24aa4100000001a0be66c100000002ee36498100000001a0cd162100000001a0c6779100000000a6b840610000000782bd62b10000000588fbfaa1000000058db1b5d100000003e83b1c8100000004e6a93951000000034184de51000000034547d72100000001f41d5f6100000002ee36498100000001a0cd162100000001a0c6779100000000a6b84061000000034177195100000001f4125b6100000001a0b83d6100000000a6acdea100000001a0c6ecc100000000a6b89e2100000000a6b35281000000000000000,0x3b730010000000018d200000000000d4d1a88000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,2,7],⟨[0,1],[]⟩⟩,[(8790,.height 7),(31543,.vote 1 2),(14790,.vote 4 5),(18735,.vote 5 6),(7841,.vote 6 7),(2235,.both 3 4),(4164,.both 4 5),(5005,.nested 5 6),(6898,.both 6 7)],0x1000000090c6ac56100000007e35439f10000000656c468d100000006f8adebd1000000079d0978710000000625f4f67100000005047bfc61000000055cd4a92100000004def22551000000048eecbe5100000003727dee010000000337b4ee410000000405ad580100000002ae74762100000002ae737901000000019bdf95c10000000598a8a92100000004b43c4351000000040578a7410000000332beb53100000002ae488d810000000269aff7b100000001572150910000000269c66f4100000001573409810000000157330c61000000008945a541000000048ef484310000000337be142100000002ae78fbf1000000019be3fe810000000269dc684100000001574659010000000157455be10000000089544b4100000002ae4d7cd1000000019bc132610000000157263fd100000000893b6801000000015738f8d100000000894a626100000000894997e1000000000000000,0xecc32d4000000000001310000000060c9c0000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,5,7,2,9],⟨[0,1],[]⟩⟩,[(8557,.height 7),(29845,.vote 1 2),(5065,.vote 3 4),(17188,.vote 4 5),(20360,.vote 5 6),(6215,.vote 6 7),(226,.successor 3),(2464,.both 4 5),(3943,.nested 5 6),(6137,.both 6 7)],0x100000009be1cc9c100000008a6a7243100000007c78a0f8100000007cbef3d7100000008fa20ece100000007039d5441000000061381b00100000005e99cd761000000045e7df98100000003d7fe43110000000412a13361000000038c284da100000003fdb2d73100000002f4c34ed10000000211d6bbf100000001c60e67e1000000059a6dabb100000004cea51771000000044fac7e4100000003a685837100000002f4e0098100000001f8a2ec81000000017a6fb3e1000000025d776f51000000017a61f84100000000e314d55100000000975a22a100000005b9b12e71000000045a87b871000000036a6c1431000000038c344ce10000000200e5ba3100000001c619e5c1000000017a61f84100000000975a22a10000000248cc3f4100000001c625e501000000009765a08100000000975aa401000000000000000,0x76632d30005000000004024c920800000002000d31934c1000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,2,11],⟨[0,1],[]⟩⟩,[(7661,.height 7),(30225,.vote 1 2),(4583,.vote 3 4),(16812,.vote 4 5),(21658,.vote 5 6),(7630,.vote 6 7),(202,.successor 3),(2206,.both 4 5),(3530,.nested 5 6),(5494,.both 6 7)],0x100000008ba657c6100000007c030ee0100000006dc443d5100000006fd118e2100000007f28094010000000647b1e201000000054285eca1000000054b36da8100000003e95ac1610000000370f26a21000000038e701de1000000032d2458810000000392c2e4e100000002a59a360100000001da5eaca100000001969367410000000504f183e1000000044e7b4f6100000003dd7ea6e10000000344b34d8100000002a5a65e8100000001c3d013210000000152d94ce1000000021e17bcc10000000152d0252100000000cb53d2e100000000878b59c100000003e5bece21000000032d0973810000000196824b410000000152bdd5a100000000877cb3c1000000020b8a59010000000196935841000000008788e3c100000000878190c1000000000000000,0x4000003b4e1cb4c000500000000020190c9a600000000002000698753b4e928000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,5,7,2,13],⟨[0,1],[]⟩⟩,[(5734,.height 6),(3801,.height 7),(31426,.vote 1 2),(5550,.vote 3 4),(18286,.vote 4 5),(21332,.vote 5 6),(6059,.vote 6 7),(39,.successor 3),(2576,.both 4 5),(4122,.nested 5 6),(1075,.both 6 7)],0x10000000a416dafb100000009120097c100000008655685910000000831bc6ce100000009705d01a10000000750ff71a100000006876dadc1000000062eaa882100000004a7a433410000000404965e310000000458b53ae100000003b59ffb61000000042c2918e10000000317506b410000000229d6805100000001dad148a10000000606cfb9d10000000526858351000000048905fa4100000003ea7bfca1000000031749f491000000020f7e05c1000000018bab2bd10000000278ef7071000000018ba2041100000000ed59cf71000000009e45c2e100000003bf33c0d100000003b5937ca1000000022ec110d100000001daceb2c1000000018ba20411000000009e45c2e100000001dac23401000000009e432d01000000009e3bda01000000000000000,0x3b31c9a6000400000004992410000000080698c9a608000000000000002000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,5,7,2,15],⟨[0,1],[]⟩⟩,[(1511,.height 6),(6781,.height 7),(31013,.vote 1 2),(4860,.vote 3 4),(17239,.vote 4 5),(21378,.vote 5 6),(6537,.vote 6 7),(163,.successor 3),(2343,.both 4 5),(3749,.nested 5 6),(4428,.both 6 7)],0x10000000944c77a710000000838148df1000000075f3138a1000000076bd58201000000086a0579010000000698e0530100000005adc985d1000000059f57bda1000000042d7cc37100000003a7accba100000003d2c9c271000000035f9d366100000003cb90c6e100000002cfa91d5100000001f7d63b4100000001afce9681000000056de3ed4100000004a928c481000000041aa752b100000003813a066100000002cfa934c100000001dfd26a510000000167d6de71000000023fbcfe310000000167d24a9100000000d7ef3bc1000000008fef8781000000035f999fa100000001afce9fe10000000167d24a91000000008fef878100000001afcb0921000000008fef90e1000000008febe761000000000000000,0x80003b30e4d300020000000012326980000000080698753b30400000000000000,8⟩,
  ⟨⟨[0,0,1,1,5,7,2,21],⟨[0,1],[]⟩⟩,[(4585,.height 6),(4165,.height 7),(32570,.vote 1 2),(4496,.vote 3 4),(14951,.vote 4 5),(25064,.vote 5 6),(9179,.vote 6 7),(2373,.both 3 4),(580,.successor 4),(2038,.nested 5 6)],0x100000009a10d7321000000089d204db100000008b9b700e10000000818da956100000007ee3544910000000681502e91000000068fe340a100000005d1df742100000006ada3d23100000005a6bde26100000004f7d32881000000041ca7fb01000000033f3760f1000000021bb8e941000000036d3827a1000000022c02de010000000510656ca100000004555710310000000419f020e100000002cb4483110000000264b291a100000002e900ccb100000001b6a16dc1000000021bbeff6100000000f846552100000001b69fe1a100000000cd22a6010000000379193a3100000002d8c49d610000000229d9e38100000001b5400901000000016c6188a10000000091bd9201000000016c6ab0610000000091c4e5010000000091c3a821000000000000000,0xe4c0001a8000000000324201020000000393080480d300008000400000000008000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,2,23],⟨[0,1],[]⟩⟩,[(4195,.height 6),(3709,.height 7),(31240,.vote 1 2),(4462,.vote 3 4),(17659,.vote 4 5),(24801,.vote 5 6),(9264,.vote 6 7),(2171,.both 3 4),(633,.successor 4),(1865,.nested 5 6)],0x1000000089dd2f1e100000007b2ea1e1100000007d2e819610000000745944a210000000712e118b100000005cad59ab100000005d82787a1000000053025e2e100000005ed7a67d10000000502c8ac310000000462c225c100000003a012ab8100000002f2bed28100000001e80a87c10000000305600ad100000001e5580c01000000048de0bfa100000003e5a159d100000003baf4f3e10000000282dfb271000000022ad968a10000000298246d110000000182c1b46100000001e812dba100000000dd5c7be10000000182b539d100000000b0029801000000029abf983100000001900ae381000000014d598ed1000000008552dc01000000014d7072310000000085652b8100000000855b2fe1000000000000000,0x62200019300000000000303000000000000000c4610200c98000100000000000000008000000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,5,7,2,29],⟨[0,1],[]⟩⟩,[(5053,.height 6),(2807,.height 7),(30821,.vote 1 2),(5285,.vote 3 4),(18247,.vote 4 5),(26931,.vote 5 6),(8610,.vote 6 7),(2246,.nested 5 6)],0x1000000090fa55881000000081eb4700100000008180d8e8100000007795dc70100000008584fc08100000006968f088100000006564cd68100000005a59e200100000004e4db338100000004140b640100000004948c1e8100000003c3bc4f0100000002aaa032810000000232299301000000023229930100000001e1da7e0100000004fba4f101000000045b031d8100000003c3ce9e8100000003232ccb0100000002828af78100000002176f888100000001919490c100000001918b690100000000f0ed3f0100000000f0ed3f0100000000a09e2a010000000262628b8100000001e1e1d10100000000a09e2a0100000000a0a57d01000000000000000,0x34c100100000000320800000000000d303090000000000000000000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,2,31],⟨[0,1],[]⟩⟩,[(4825,.height 6),(2681,.height 7),(30390,.vote 1 2),(5100,.vote 3 4),(18608,.vote 4 5),(27160,.vote 5 6),(9092,.vote 6 7),(2145,.nested 5 6)],0x100000008a8b6a34100000007c29f708100000007babf72c100000007257cffc100000007f81de5c1000000064a9eb9c1000000060d4046c1000000056487870100000004ac7555c100000003e50d5c81000000045fc11ac10000000398592181000000028be9a6010000000218def7010000000218def70100000001cc2abc0100000004c3d36401000000042a69194100000003987f954100000002ff154a810000000265aaffc100000001ff61b241000000017f89bae1000000017f85270100000000e61cb10100000000e61cb101000000009968760100000001cc1fbf81000000009959d00100000000996c1f81000000000000000,0x1a6045004000000000620c240000000000069818698000000000000000000008000000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,2,39],⟨[0,1],[]⟩⟩,[(3472,.height 6),(6264,.height 7),(38892,.vote 1 2),(24758,.vote 4 5),(14120,.vote 5 6),(443,.successor 2),(3234,.both 3 4),(6026,.both 4 5),(2791,.successor 5)],0x100000008d610836100000007d2fd82010000000637c39411000000073fb636910000000752d6912100000005c5712b2100000004a9f741a1000000055564050100000004c3432b6100000004ea3f01810000000328528021000000031ab38541000000056ed12e51000000037e269041000000037e128be100000001f0bebf8100000004d7e1f9c1000000043824a861000000042508b69100000002aac3ab21000000029e0c350100000002963ce181000000012a071541000000037e1ff32100000001f0c9eae100000001f0b93c9100000000c6ba0601000000037e09fa2100000001f0b79b6100000001f0a6ed1100000000c6ab600100000001f0b2187100000000c6b44f8100000000c6a6f741000000000000000,0x700100070000018d940200000000000d000000e000000003b1dac6800000004000000001000000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,2,47],⟨[0,1],[]⟩⟩,[(706,.height 6),(4859,.height 7),(28877,.vote 1 2),(3852,.vote 3 4),(21182,.vote 4 5),(28478,.vote 5 6),(11990,.vote 6 7),(56,.both 4 5)],0x1000000071a08d881000000067ad1918100000006aac28481000000060dbc210100000006ac3e8701000000056dcff901000000056c17ab8100000004ced4fd0100000004b8713381000000041af23a01000000042d6cd281000000038fedd90100000002eb85cf81000000025ec9210100000002df7bb101000000025477500100000004c3319f8100000004382d3e8100000003cb17ce01000000033f5e8c0100000002b496760100000002285b7dc1000000019e151e0100000001a9a6a681000000011ce9f80100000001a10d2301000000011608c201000000002f470201000000002865cc010000000003709b01000000000000000,0x20000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,2,55],⟨[0,1],[]⟩⟩,[(3024,.height 6),(4714,.height 7),(31800,.vote 1 2),(3609,.vote 3 4),(22713,.vote 4 5),(21290,.vote 5 6),(4784,.vote 6 7),(1127,.successor 2),(2817,.both 3 4),(2431,.both 4 5),(1690,.successor 5)],0x1000000086723fd6100000007afec0e31000000068f70b0d10000000702ec1cc10000000702e2749100000005a8d0b49100000004f33c9b3100000004fbcacec100000005b8596fb1000000053729a9010000000404121f3100000003a1b31a6100000003b7a7c201000000025d97180100000003612d480100000002071aa00100000004026a4d6100000003a1b6ce31000000034b3b4cc10000000247a4549100000001f122dec1000000028c112fe10000000144140a61000000025d97d1a1000000010389540100000001b097180100000000ad08e00100000001b097180100000000ad08e00100000000ad0999a1000000000000000,0x24000600000000030000000000009800000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,5,7,2,63],⟨[0,1],[]⟩⟩,[(3879,.height 6),(3879,.height 7),(30930,.vote 1 2),(4753,.vote 3 4),(22299,.vote 4 5),(27648,.vote 5 6),(6612,.vote 6 7)],0x1000000093390e70100000008559b9d010000000899999e8100000007bba4548100000008ab94e40100000006efaa500100000006efaa50010000000611b5060100000005a2ba610100000004c4c517010000000533bfbc010000000455ca720100000003af527a810000000308da83010000000308da83010000000299dfde0100000003e6cfcd010000000377d528010000000308da83010000000299dfde01000000022ae5390100000001bbea9401000000014cefef01000000022ae53901000000014cefef01000000014cefef0100000000ddf54a0100000000ddf54a01000000000000000,0x2020000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,2,66],⟨[0,1],[]⟩⟩,[(14883,.height 3),(33333,.height 7),(2752,.successor 1),(2107,.gap 3 6),(16989,.gap 4 6),(13592,.nested 5 6),(16344,.successor 6)],0x10000002b84a99521000000243b1a93210000001b8a42f1810000001d74e9a20100000017be12540100000019815ae48100000013f1f40601000000141de25c8100000013f202ac01000000141df4ac010000000c59b76a010000000c0b027d0100000014e2b8fc810000000ca86504010000000ca87afd0100000005b22d75010000002844d128d1000000213a4940c10000001a95076701000000164f5040a100000011169e58010000001116b45101000000097e5e128100000011169e5801000000097e4bc301000000097e5e128100000003cc1e4e010000001c01a5fe21000000164f69e3210000001116b451010000000d4a83b381000000097e5e1281000000097e70620100000003cc2cf401000000097e5e128100000003cc1e4e0100000003cc2cf401000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,5,7,2,67],⟨[0,1],[]⟩⟩,[(14820,.height 3),(33333,.height 7),(2776,.successor 1),(2156,.gap 3 6),(16976,.gap 4 6),(13581,.nested 5 6),(16357,.successor 6)],0x10000002b784cd5510000002430eff5910000001b842fc4810000001d6cec584100000017b8cfe4810000001979d75ea100000013ed68b18100000014182a6ee100000013ed68b18100000014182a6ee10000000c569a4b810000000c0728c54100000014deb3ef010000000ca5fb57010000000ca5fb570100000005b11e760100000028ca512f5100000021338f9a910000001a8fa588a1000000164adad191000000111334ee41000000111334ee41000000097c7443e100000011132f7001000000097c6fb001000000097c6fb00100000003cb5fe001000000164adad191000000111334ee410000000d47d5f8a1000000097c7443e1000000097c7443e100000003cb638981000000097c6fb00100000003cb5fe00100000003cb5fe001000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,5,7,2,71],⟨[0,1],[]⟩⟩,[(14506,.height 3),(33333,.height 7),(2894,.successor 1),(2405,.gap 3 6),(16911,.gap 4 6),(13529,.nested 5 6),(16422,.successor 6)],0x10000002b3a5f8fd100000023fde1e4110000001b6550ef810000001d44b27e41000000179da935810000001953a589a100000013d6017b8100000013fafbbae100000013d6017b8100000013fafbbae10000000c46b207810000000bf3e03f4100000014c9f5e0010000000c997355010000000c9973550100000005ab6cf10100000029337b460100000021a429fd410000001a759c7ea100000016adf5af0100000011027843410000001102784341000000097327e4e1000000110272c5010000000973235101000000097323510100000003c7a7ba010000001102784341000000097327e4e1000000097327e4e100000003c7ab6381000000097323510100000003c7a7ba0100000003c7a7ba01000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,5,7,2,75],⟨[0,1],[]⟩⟩,[(6541,.height 4),(40736,.height 7),(16620,.gap 4 6),(18529,.nested 5 6),(17575,.successor 6)],0x10000002e97cb51e100000026d3d579210000001f7d18bf410000001f0fdfa0610000002152202881000000243d2d94a10000001c098511810000001c7937bbe100000014ebe2914100000014b546770100000011784ee3810000001141b2c94100000014b542cd810000001141ad4b010000000a5aa33b8100000007c3fb57010000002c00f02861000000243d01a2a10000001c79131ce10000001e6a1142d1000000174bcb91410000001141a1b2410000000cf139bae100000011419c34010000000cf135270100000007c3ecb101000000052d487601000000121e8405a10000000cf139bae1000000052d4c1f81000000052d487601000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,5,7,2,79],⟨[0,1],[]⟩⟩,[(6349,.height 4),(40752,.height 7),(16770,.gap 4 6),(18496,.nested 5 6),(17633,.successor 6)],0x10000002e820bff8100000026c1b2d5810000001f6411e3010000001f0159ab810000002135bfc101000000242c4238810000001bf22dba010000001c6be90e8100000014dcedd50100000014ab938e01000000116b09ac010000001139af650100000014ab84e8010000001139996c010000000a55c2740100000007c051d7010000002bec9b6281000000242c4238810000001c6be90e810000001f0164a80100000017410b7e010000001139af65010000000ceb4560810000001139996c010000000ceb33110100000007c051d701000000052ae13a010000000ceb456081000000052aefe001000000052ae13a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,2,87],⟨[0,1],[]⟩⟩,[(28226,.height 7),(6484,.gap 3 6),(8102,.both 4 5),(39284,.nested 5 6),(17904,.successor 6)],0x10000001ebe1f7cf1000000187d5a1ff100000011c99c6911000000125ea7dcb100000010542ee8c100000013fa4748810000000de9ea74410000000e951741410000000cad45c5e10000000d97c6b5c100000008f903dde10000000a9d0709c10000000598f6ef3100000003426acbc100000002c3c28601000000013c0752010000002644f525210000001ee73a902100000017ab9314e100000019765aa48100000012f435654100000011bffdacc10000000de98b53c100000008abf7b76100000005679e7fc100000004b20f0d01000000024ea12c010000000c3251ebc1000000094c48fbc10000000173047801000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,5,7,2,95],⟨[0,1],[]⟩⟩,[(42653,.height 7),(9807,.vote 4 6),(10980,.vote 5 6),(24373,.nested 5 6),(12187,.successor 6)],0x10000002de868f1810000002719187dc100000022f4ff9a810000002049c80a01000000252e7b52c100000023b1712e410000001f8d584b010000001ce220ba810000001df69129410000001b3d41cf010000001a8ee9d9c100000017d59a7f8100000012ab2722810000000f437fd3010000000d9ea0e7810000000a36f9980100000028dbb31b01000000220c69fa410000001b3d20d9810000001d823c470100000016b2f3264100000016b2f32641000000110636d1e10000000d9e8e98010000000a36eaf2010000000a36eaf20100000006cf474c0100000006cf4af581000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,7,2,103],⟨[0,1],[]⟩⟩,[(2837,.height 3),(33796,.height 7),(14800,.wait 1 2 1),(14770,.gap 3 6),(17607,.gap 4 6),(16189,.successor 6)],0x10000001d1e26f08100000018de557e810000001994b38781000000179d0a848100000012565b9d81000000105eb29a8100000011b5bbb1810000000fbe0d1d8100000011b5bbb1810000000fbe0d1d8100000009d6c2198100000007df08638100000015a54956010000000d1e55e3010000000d1e55e30100000005e74735010000001a7e415301000000163e77340100000015a524b7010000000dbee2f6010000000d1e44cc010000000d1e44cc0100000005e7388f0100000011b5a9ad0100000009d6b3990100000009d6b3990100000003ef7b0a0100000009d6b3990100000003ef7b0a0100000003ef7b0a01000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,1,5,7,2,111],⟨[0,1],[]⟩⟩,[(39632,.height 7),(3389,.vote 4 6),(1838,.vote 5 6),(8616,.successor 1),(24124,.gap 4 6),(6893,.nested 5 6),(15508,.successor 6)],0x100000023ff939f410000001e9b3635810000001bded605410000001936d8cbc10000001e723959a10000001bbff1eca1000000190dd671a1000000165b9482e100000011161035410000000e6e1df8410000000e4510a1a10000000b92d9af6100000015916aaa8100000012bb2427010000000ac8b38081000000081685b6010000002608b903610000001fadd2cea10000001902d179a10000001a9362428100000014387c0dc10000000d310e0fe10000000a039af58100000011f949b0010000000d7af744010000000816945c01000000056462e801000000056462e801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,7,2,119],⟨[0,1],[]⟩⟩,[(39629,.height 7),(4216,.vote 5 6),(6575,.successor 1),(23102,.gap 3 6),(9952,.nested 5 6),(16527,.successor 6)],0x1000000249f7530010000001ecdc071010000001c36a8dac10000001a2a8e52810000001526515e6100000013e7aea10100000011e2d872c1000000101280fd01000000194b44750100000017959a38810000000ef7740d010000000d0a4c7e0100000014a7a0d0010000000a53d0680100000011365b580100000007bedc4e01000000256acece010000001edcfd5201000000194c1c858100000011c674fe010000000dcd979c010000001474d100010000000a86aede0100000011365b580100000007bedc4e010000000ce8c482010000000529e834010000000529e83401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,2,127],⟨[0,1],[]⟩⟩,[(23660,.height 7),(6113,.gap 3 5),(17228,.both 4 5),(38170,.nested 5 6),(14829,.successor 6)],0x10000001b6f82f981000000161151c3010000000b03387b2100000010fb9540010000000a0e17670100000011e5b33701000000083c4bafc10000000d7edba7010000000577d59a4100000009a9ff9f810000000407cada4100000006dc2af981000000080a56a7e1000000054369dc81000000027ef3c701000000010ee907010000002205f85f810000001bb43f690100000015aafb260100000015a1915d010000001047320d010000000cd19e722100000008b0f99f810000000ad2ad0de100000007183882810000000453c26d0100000001f9505a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,21],⟨[0],[1]⟩⟩,[(14875,.vote 1 2),(10727,.vote 2 3),(14520,.vote 3 4),(32454,.vote 4 5),(12997,.vote 5 6),(190,.both 1 2),(190,.successor 2),(2772,.both 3 4),(2772,.both 5 6),(8505,.late 1 7)],0x10000000aa27ed7c100000008fd5fdd8100000008a3b50bc1000000077993ae1100000006a4ee840100000006a4f0fdc100000005506d2a41000000057acd265100000004a62b40810000000632b3b22100000004faf0e9810000000450ae35410000000351adf58100000003fd0f2c0100000002a88e9cc100000001a9303f4100000001541151c1000000027d7874c10000000153b3fe81000000023797b6a100000001a9aeed4100000000ff6c390100000000aa45f88100000000aa45f881000000000000000,0xa2441000000c941000000000200000,7⟩,
  ⟨⟨[0,0,1,1,5,3,23],⟨[0],[1]⟩⟩,[(16270,.vote 1 2),(10132,.vote 2 3),(15604,.vote 3 4),(31983,.vote 4 5),(14439,.vote 5 6),(1938,.both 3 4),(1938,.both 5 6),(7696,.late 1 7)],0x100000009ce1525c1000000086b4c9d41000000080d90348100000006f920dd210000000644e4b2010000000662492c410000000518cf78410000000530755aa10000000474129e41000000056eac49010000000475acc64100000003ee546681000000031a4bc7c10000000436f2d7a100000002e552926100000001f4c2f741000000018b8bbbe1000000023ad663210000000151a0454100000001299c192100000000770b3d4100000000770b3d41000000000000000,0xa24208000003250400010810000800000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,5,3,29,1],⟨[0],[]⟩⟩,[(20792,.height 7),(26583,.vote 1 2),(31783,.vote 6 7),(126,.both 1 2),(58,.successor 2),(1444,.wait 5 6 5),(12772,.nested 6 7),(6442,.slope 5 6)],0x100000012d4fa2041000000104444e4410000000e56297f210000000d247e6b610000000ba60e4cc10000001105fec6010000000ba52f12810000000a733cc10100000008f4cb45410000000a768e5d0100000008f81ce14100000007c4784ba100000006460572c10000000ac3c135e100000008f924d90100000008f8459ec1000000072d60a7010000000730b24301000000056419aa0100000005f9d53ee1000000047b5fabc100000001cae8780100000009de6fc841000000072a82526100000006455202c1000000055fdb5c0100000008f4e35d41000000055efc21c1000000047984946100000003940c9081000000047cd6306100000003975e2c8100000002b0345b0100000001cabafa01000000047d9391e100000003986b710100000003978c36c100000002b21b7b0100000002b56d170100000001ce48ba0100000002b079c64100000001cafdab01000000000000000,0x1a0000000000004000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,29,2],⟨[0],[1]⟩⟩,[(27785,.vote 1 2),(12120,.vote 4 5),(30942,.vote 6 7),(4791,.wait 5 6 5),(10031,.wait 6 7 7),(14331,.late 1 8)],0x10000000ed6c50c410000000c826bbac10000000bb6a1bbe10000000a320d806100000009f4d777a10000000d28de39a100000009f4d777a100000008980a1f6100000008330d336100000008980a1f61000000076b25672100000006fe06be6100000005db558df10000000707316ae100000005db54f4c100000005db54f4c100000004af787ea100000004af787ea100000003839c088100000003c9fffc6100000002edae66a1000000012be31c41000000073cef9ba10000000707172ae100000005db3e74c100000005db3e74c100000004af65bea100000003e77c126100000002ed9dc75100000002ed9688010000000257aba0010000000257aba00100000001c1c0b80100000001c1c0b801000000012bd5d001000000012bdb9c41000000000000000,0x60000000200000070000081007000000000380000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,29,3],⟨[0],[1]⟩⟩,[(23958,.vote 1 2),(12909,.vote 4 5),(26193,.vote 6 7),(6071,.wait 5 6 5),(12711,.wait 6 7 7),(18158,.late 1 8)],0x100000012cd3134c10000000f955f85610000000ed7629ae10000000ceafd11610000000c9d79fca100000010ac7c50a10000000c9d79fca10000000ae37be7610000000a63915e610000000ae37be76100000009663a9b2100000008dbfabd61000000076ba69bf100000008e78570e1000000076b9900c1000000076b9900c100000005efac90a100000005efac90a10000000473c0208100000004ccf8696100000003b5d783a1000000017be7404100000008e7c152e1000000076bcc54c1000000076bcc54c100000005efd756a100000004f284da6100000003b5e47b5100000003b5dc100100000002f7e3400100000002f7e340010000000239ea70010000000239ea7001000000017bf1a001000000017bf85c41000000000000000,0xf00000018000100000,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,5],⟨[0],[1]⟩⟩,[(20990,.vote 6 7),(9326,.both 1 2),(12800,.wait 5 6 5),(21441,.nested 6 7),(35442,.late 1 8)],0x10000001a7bd7ccc100000015b434e841000000151fc62c610000001fb30b040100000017dcb7ddd100000017e036cf2100000012c6e889010000001b23d2ea4100000013d1e7b3c10000001b23d2ea4100000013d1e7b3c1000000161e1447210000000fa5b5da610000000f203e7fe10000000fa5bf31010000000c849d82410000000c849896410000000c84989641000000096371fb810000000cbaa076e100000007d2d55781000000032124c601000000119de589010000000c8498ce81000000100d5151410000000a6e7961c1000000100d5151410000000a6e7961c10000000cbaa5f52100000007d2d9eb61000000064250df0100000004b1bca74100000004b1bca7410000000321286f8100000006a9d802c100000003211f8001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,7],⟨[0],[1]⟩⟩,[(31183,.vote 1 2),(15310,.vote 4 5),(20537,.vote 6 7),(3774,.wait 5 6 5),(10463,.wait 6 7 7),(2562,.late 1 6),(16171,.late 1 8)],0x100000012ca64bf510000000fa02473110000000eb24418310000000d4f2af4910000000cb59efe7100000010ad5fc4310000000c7d7696310000000b37365d910000000a77756b110000000b37365d9100000009783a6481000000091f18fb210000000779df0cc100000008b70dee410000000779cfdcc10000000741a7748100000005fb0d51a100000005fb0d51a1000000047c4ac68100000004ef58989100000003bcf8b0f1000000017ec5b0410000000779e8fd8100000005fb22424100000004fbe953c100000003bcf0d42100000002fd7ecc01000000023e1f1901000000023e1f1901000000017ebf6601000000017ece1081000000000000000,0x80000c0010c000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,5,3,29,9],⟨[0],[1]⟩⟩,[(24395,.vote 1 2),(4062,.vote 2 3),(16147,.vote 6 7),(668,.both 1 2),(5983,.nested 2 3),(7650,.wait 5 6 5),(14998,.nested 6 7),(24731,.late 1 8),(1366,.slope 5 6)],0x10000001426027bc100000010e15fb1e10000000fedcd65c10000000eaf0e3b810000000c822b0dc1000000187fd5a4c1000000121f281b41000000104717c0810000000d85f54dc10000000d0d6574c10000000ae08247010000000d03be28410000000a7edcf9a10000000b52820981000000082856de410000000c68fc520100000008b39402810000000686ae17810000000686b1c10100000007407361c100000005705b8ae1000000022ced3e010000000eb5aa0dc10000000a81e9c2410000000906a9fb0100000006ff2d93c100000006be0cd041000000050e8bdea100000005e2349801000000034342e781000000022cd745010000000343697941000000022cf59781000000000000000,0x20000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,11],⟨[0],[1]⟩⟩,[(28284,.vote 1 2),(22188,.vote 2 3),(14982,.vote 4 5),(10309,.vote 6 7),(6059,.nested 2 3),(6059,.late 1 6),(6059,.late 1 7),(6059,.late 1 8)],0x100000010edbc09010000000d4c4511e10000000c86f6aa810000000ad5971001000000097ae42e0100000012f5c85c010000000d34501b810000000ad5971001000000097ae42e010000000820314c0100000006c57e6a010000000893c2420100000006c57e6a0100000007c984938100000005141ecf810000000876de0481000000056acb8801000000041018a601000000041018a60100000004bd7217010000000362bf3501000000015ab2e2010000000876de0481000000056acb88010000000362bf35010000000466c55e8100000002080c5301000000015ab2e201000000015ab2e201000000000000000,0x800000000800808000c00000001000,7⟩,
  ⟨⟨[0,0,1,1,5,3,29,13],⟨[0],[1]⟩⟩,[(27917,.vote 1 2),(10118,.vote 4 5),(17142,.vote 6 7),(394,.both 1 2),(4504,.wait 5 6 5),(13671,.nested 6 7),(22426,.late 1 8),(3829,.slope 5 6)],0x1000000151658b7610000001120839c01000000100fce72e10000000f2bc0b7010000000d8a2da76100000012acb8d0c10000000da62e8c410000000d30b676c10000000b8f26f2410000000c6d25c4410000000aca287e010000000a41375761000000089fab5e010000000a5f963b6100000008d47473e100000008f07558c100000007d3ecc2c100000007105c104100000005def032810000000685f743a100000004e472608100000001f4f7120100000006aad0ba6100000005b03ffec100000004b5cd240100000003bb3ff38100000002ef8315c100000001f5020e8100000002ef84224100000001f4fe0801000000000000000,0x8002000100000,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,15],⟨[0],[1]⟩⟩,[(27518,.vote 1 2),(30669,.vote 4 5),(10112,.vote 5 6),(12059,.vote 6 7),(4690,.wait 5 6 5),(9821,.late 1 7),(5130,.late 1 8)],0x100000010877118c10000000de9498e610000000d2ff04ec10000000cfd97f7c10000000b7799d4010000000f61df49c10000000c0a5e7fc10000000bd80628c10000000a5208050100000009a6172dc10000000806ecde810000000880855ec100000006e15b0f8100000006e163870100000005bbd1b80100000005bbd1b80100000004963fe90100000004963fe9010000000370ae1a0100000003ea3686a100000002ddd8c86100000001258a7c0100000005bbde15010000000370bb9b8100000001b865b30100000001259922010000000125895781000000000000000,0x1000004000400c000010,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,21],⟨[0],[1]⟩⟩,[(23143,.vote 1 2),(30555,.vote 3 4),(3815,.vote 6 7),(84,.both 1 2),(84,.both 3 4),(1226,.both 5 6),(12993,.nested 6 7),(21204,.late 1 8),(6895,.slope 5 6)],0x100000010e7b8be910000000f760eb8210000000e62aca2410000000da1e82cf10000000cb6f882d10000000ed1b068710000000a4e006bf100000008debceb7100000007f3ce2d91000000098a7b9421000000089f8cd64100000006e178a59100000005f68a5dd10000000aa466f8110000000939ef2ad100000007bbe30d11000000064c9cc7d100000006f85b7081000000053a44f131000000061e23cac1000000049699d55100000001d5d652010000000467e81141000000037cf9c9810000000292143ae100000001a726694100000002c0b45ce100000001d5ccf5c100000002c0c4d7a100000001d5d7f241000000000000000,0x10000000200000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,23],⟨[0],[1]⟩⟩,[(26543,.vote 1 2),(27889,.vote 3 4),(15128,.vote 4 5),(8738,.vote 6 7),(4839,.wait 5 6 5),(10133,.late 1 7),(6729,.late 1 8)],0x100000010c74a63e10000000fca97a8310000000ef85816910000000e05fa86b10000000d08eea9710000000ede5f30510000000b19853c510000000a412092b1000000092a1bcf310000000a412092b10000000874c3e461000000085671768100000006b7d33c510000000990ebd4010000000838f0bf0100000006e0f5aa010000000588fa95010000000588fa95010000000430ff80010000000499d9a4b1000000035bdf87d1000000018109560100000003f1a7e26100000002f53be55100000001c6633e01000000012eecd401000000012edcb041000000000000000,0x8100040220080000200,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,5,3,29,29],⟨[0],[1]⟩⟩,[(18285,.vote 1 2),(5349,.vote 3 4),(38194,.vote 4 5),(14748,.vote 5 6),(8001,.vote 6 7),(198,.both 1 2),(2887,.both 5 6),(4619,.nested 6 7),(7719,.late 1 8)],0x1000000095f659211000000089a9d941100000008409398410000000896b9cc0100000007b3c96de10000000881ba0f7100000006c66069f100000006e474172100000005edf5d281000000051ffc7e61000000043d0d705100000005322d122100000004282237210000000400f74871000000038bb714f100000002f6f93eb1000000027739d4f1000000027739d4f100000002141701e1000000024f37aea100000001bb66a43100000000b162280100000002c55586210000000213fbbf2100000000b152b1e1000000010a06c97100000000b1565b61000000000000000,0x10000000000000000200000004000000100000000000010000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,29,31],⟨[0],[1]⟩⟩,[(18996,.vote 1 2),(7411,.vote 3 4),(37790,.vote 4 5),(16531,.vote 5 6),(9978,.vote 6 7),(1947,.both 5 6),(3894,.late 1 7),(3454,.late 1 8)],0x100000008b36802e10000000842368ff100000007e507246100000007d2d933a10000000710ff5b6100000007df219671000000063aacde71000000062e647ba100000005645a61810000000514155ae10000000445f31fd10000000489efc3a100000003b7b567a10000000468e076f100000003ce5a5bf10000000333d440f100000002994e25f100000002994e25f10000000202e02be10000000222f98fe1000000018c8b95d100000000c5a3b4010000000166ca4ba1000000007798c3e1000000007798c3e1000000000000000,0x2048100000000000000000000000000a020000000010000000000700000000100000200000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,29,35],⟨[0],[1]⟩⟩,[(21434,.vote 1 2),(44518,.vote 4 5),(17024,.late 1 7),(17024,.late 1 8)],0x100000020580780010000001a7e8ba00100000018bbc9800100000016d4ba000100000014edaa80010000001c89e8800100000014edaa800100000013069b0001000000111f8b800100000013069b0001000000107d3100010000000f387c00010000000caf120001000000111f8b80010000000f387c00010000000f387c00010000000caf1200010000000caf12000100000009834d8001000000079c3e000100000005b52e800100000003ce1f000100000009834d8001000000079c3e0001000000079c3e000100000005b52e800100000005b52e800100000003ce1f0001000000000000000,0x240000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,29,39],⟨[0],[1]⟩⟩,[(7043,.vote 1 2),(49174,.vote 4 5),(8227,.both 1 2),(17778,.late 1 7),(17778,.late 1 8)],0x10000001ffc10c74100000018b16d19c100000017d7614fb10000001cc96f2a0100000015daf592010000001c5e89c4a10000001426ce8ee1000000182771d15100000011e1b1a60100000017545590110000001138265401000000129cbdda710000000d3ee26801000000122a2c98e10000000fe50fb0010000000f83ff50e10000000d3ee268010000000d3ee2680100000009ef29ce0100000009ebe238e100000005f5e5e20100000003f943ec0100000007f287d80100000005f5e5e20100000005f5e5e20100000003f943ec01000000000000000,0x500000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,43],⟨[0],[1]⟩⟩,[(21766,.vote 1 2),(45001,.vote 4 5),(16617,.late 1 7),(16617,.late 1 8)],0x10000001f92133b0100000019dc6468410000001824690f010000001648fe8401000000146d93f9010000001bdb3e2501000000146d93f9010000001292296e0100000010b6bee3010000001292296e010000001057a994010000000edb5458010000000c6170f4010000001292296e010000001057a994010000000edb5458010000000c6170f4010000000cffe9cd01000000094914b701000000076daa2c0100000005923fa10100000003b6d51601000000076daa2c0100000005923fa10100000003b6d51601000000000000000,0x120000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,29,47],⟨[0],[1]⟩⟩,[(8232,.vote 1 2),(49827,.vote 4 5),(7881,.both 1 2),(17030,.late 1 7),(17030,.late 1 8)],0x10000001ea38c7ed100000017a771214100000016d69315110000001b93628b1100000014ef8de6010000001b2cf6d1e1000000134dbeb8a100000017234afdf100000011211702010000001681940e0100000010bfa4b80100000011d4471af10000000cb036f801000000128599039100000010bfa4b8010000000edcdeaea10000000cb036f8010000000d52a01e010000000984293a0100000009810746a100000005b5b2560100000003ce76e40100000005b5b2560100000003ce76e401000000000000000,0x2800000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,55],⟨[0],[1]⟩⟩,[(23615,.vote 1 2),(40218,.vote 4 5),(6796,.both 1 2),(14686,.late 1 7),(14686,.late 1 8)],0x10000001a6bfb4f210000001465ffa08100000013b1df18c100000017c7b4e9a1000000120dde3e01000000176f6c508100000010a594718100000013f3fd65410000000ec5874a0100000013459935610000000e3978cc010000000f6008ea710000000af121d801000000103615f9b10000000e717e98010000000d5d3d7d810000000b7d3056010000000af121d8010000000834d96201000000083221ab8100000004ec826e01000000034856f40100000004ec826e01000000034856f401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,63],⟨[0],[1]⟩⟩,[(23653,.vote 1 2),(39549,.vote 4 5),(6914,.both 1 2),(14942,.late 1 7),(14942,.late 1 8)],0x10000001ae1ea163100000014c111b7010000001409c9b7210000001831c66531000000125e6f3e0100000017d805efc100000010efe3f941000000144cfcbce10000000f07724a0100000013bf1c2b010000000eb1f298010000000fa49d2c210000000b21f5d80100000010b2ccc3210000000f07724a010000000d98e705410000000bb07556010000000bb075560100000008597862010000000856ad3b4100000005027b6e010000000356fcf4010000000356fcf401000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,5,3,29,93],⟨[0],[1]⟩⟩,[(28569,.vote 1 2),(25123,.vote 4 5),(32395,.vote 5 6),(6,.both 1 2),(72,.wait 5 6 5),(13836,.late 1 8)],0x100000010fce194410000000e9beca8610000000de520e0c10000000de56926810000000c5966f4010000000f731708410000000c5b5654c10000000c5b9e9a810000000acf9c68010000000acd5704c10000000941503e0100000009438c78c100000007b785b201000000093c6f9f6100000007b304140100000007b2b2a5c100000006293988010000000629398801000000049f6efc010000000322eeaa810000000320b704010000000317b3c8010000000006bdd8c10000000004819e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,95],⟨[0],[1]⟩⟩,[(37416,.vote 1 2),(17037,.vote 4 5),(2301,.vote 5 6),(13978,.wait 5 6 5),(29268,.late 1 8)],0x10000001b7c84a7c10000001959eec72100000017fbf7e361000000170f50e40100000014a47fe08100000019c71159c10000001536bab101000000153571014100000011dd181d61000000125b51e6c10000000f3b77b78100000010a5de98c10000000d860469810000000bd09dc2010000000a1b2a74010000000a1b2a74010000000865b726010000000865b7260100000006b043d8010000001122bda6210000000c72f988e1000000068aba7801000000036ad9f581000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,3,29,127],⟨[0],[1]⟩⟩,[(6534,.height 0),(58105,.vote 1 2),(1307,.successor 0),(34054,.late 1 8)],0x100000021ab0f7e010000001e0228b8c10000001a59431c010000001aa40c9e0100000016d5c1ac010000001e7257900100000016d5c1ac0100000016d5c1ac01000000130776ba0100000016d5c1ac01000000130776ba01000000130776ba010000000f392bc80100000016d5c1ac01000000130776ba01000000130776ba010000000f392bc8010000000f392bc8010000000b6ae0d6010000000f392bc8010000000b6ae0d601000000079c95e401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,1],⟨[0],[]⟩⟩,[(20299,.height 7),(22700,.vote 1 2),(36943,.vote 6 7),(2571,.wait 5 6 5),(12418,.nested 6 7),(5070,.slope 5 6)],0x100000012716fb1a100000010ada268110000000ec8986f310000000eb3e583510000000c241dc61100000010ae77b2210000000c241dc6110000000c12de0181000000097fa31cf10000000c12de0181000000097fa31cf10000000971d67fb100000006db2873d10000000a91cc538100000008ced4540100000008ced45401000000070bdc5481000000070bdc54810000000548e45501000000046778139100000001c2f4560100000009a2aa03a100000007bcc2d7e100000007a80fec0100000005f9c259c100000008c12c2f2100000005f9c259c100000005e88295310000000436c1dba100000005e88295310000000436c1dba10000000428f53e610000000273c15d8100000004677526810000000385f752010000000385f7520100000002a4797d8100000002a4797d8100000001c2fba90100000001c3055341000000000000000,0x3000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,2],⟨[0],[1]⟩⟩,[(3978,.vote 1 2),(6948,.vote 4 5),(44363,.vote 6 7),(8213,.wait 5 6 5),(13757,.nested 6 7),(22740,.late 1 8)],0x100000015741898e10000001496400a21000000131cd7254100000011d6f2c2a1000000102f0a662100000012d6e538a1000000107995a6a10000000f32fc86b10000000d7e3f82e10000000ebbb752b10000000cb776d6e10000000c1c4295310000000a0a1a18510000000c0c1aa3c10000000a0a15e5010000000a0a15e5010000000808112641000000080811264100000006060c678100000005050e3b71000000020202ea010000000b8d32ed210000000b14cb7d41000000092800332100000009728b73a1000000077836c4e100000006b16e18e1000000050512cf5100000005051070c100000004040d270100000004040d2701000000030309dd41000000030309dd41000000020206938100000002020878c1000000000000000,0x6000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,3],⟨[0],[1]⟩⟩,[(22809,.vote 1 2),(17106,.vote 4 5),(25396,.vote 6 7),(6372,.wait 5 6 5),(10674,.nested 6 7),(17644,.late 1 8)],0x1000000135725724100000010206999410000000f944592c10000000e7bee9fc10000000d3e06bdc1000000112f9fc5c10000000d3e06bdc10000000c5468f3410000000ae7c7e8c10000000b6e7cc66100000009dded8e0100000009657fca8100000007ca259781000000095907f78100000007ca30b20100000007ca30b201000000063b596c81000000063b596c8100000004ac82270100000003e50b69c1000000018ed39c010000000958f8420100000007ca233b0100000007ca233b01000000063b4e3401000000053172ba0100000003e514918100000003e5235581000000031db5de01000000031db5de0100000002564866810000000256486681000000018edaef01000000018ecf1f01000000000000000,0x180010000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,5],⟨[0],[1]⟩⟩,[(25740,.vote 6 7),(3743,.both 1 2),(6496,.wait 5 6 5),(21698,.nested 6 7),(35563,.late 1 8),(6760,.slope 5 6)],0x10000001c00d9996100000018e88a218100000017961dc6d10000001c5b741d910000001690c7cb81000000193c3ff65100000014736ec461000000178498867100000011eaaf8d01000000178498867100000011eaaf8d0100000012adbcef610000000d44974e810000001046c0e6710000000f7efae0010000000d822743610000000c65934d810000000c65934d81000000094c2bbb0100000007bf6d698100000003195c96010000000ff60095110000000bb8028e010000000cabd348f1000000089e989a810000000cabd348f1000000089e989a810000000961a5fce100000005852ea7010000000632e51e0100000004a62bd68100000004a62bd6810000000319728f010000000319615801000000000000000,0x200000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,5,3,31,7],⟨[0],[1]⟩⟩,[(27767,.vote 1 2),(26761,.vote 6 7),(3273,.wait 5 6 5),(13991,.nested 6 7),(22890,.late 1 8),(5318,.slope 5 6)],0x100000012baff95e10000001127aa75f10000001001692c910000000fa4588c710000000def2aeeb100000010df2fb9610000000d27065c310000000cdf07be610000000af36cb0910000000cdf07be610000000af36cb0910000000a19b6f05100000007f7ae72710000000b058ce50100000009f1e19b010000000929bd088100000007f4b650c100000007f4b650c100000005f78b068100000004f8f0f03100000001fd34720100000006f8f7024100000004fbd2fd2100000004fbd2fd2100000002feaef80100000003fa44450100000002fbb333c100000002fbb333c100000001fd22228100000001fd25e7c1000000000000000,0xc000000040000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,9],⟨[0],[1]⟩⟩,[(29154,.vote 1 2),(16994,.vote 6 7),(5649,.nested 2 3),(1853,.wait 5 6 5),(14832,.nested 6 7),(24189,.late 1 8),(7330,.slope 5 6)],0x10000001397bf36210000001082688ae10000000f6f8ccee10000000d9f7a13b10000000b1122c4f10000001712c693710000000f4272d5f10000000da1f7f9810000000a8b49cb110000000b04b430010000000873e05d110000000a8157ba5100000007682d07b10000000afd66b68100000007d7cb5c810000000c091b6d81000000085da5b80100000006463c4a0100000006463c4a01000000053a841ef10000000217696e010000000da96cd54100000007f08285c1000000065007a95100000004450e31e1000000043b1c2121000000022da6258100000005c2df238100000003231e25010000000217696e01000000021766aac1000000000000000,0x200000400004000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,11],⟨[0],[1]⟩⟩,[(30367,.vote 1 2),(16298,.vote 4 5),(14669,.vote 6 7),(4266,.nested 2 3),(6319,.wait 5 6 5),(10585,.nested 6 7),(17496,.late 1 8)],0x100000011b306d4610000000e450772c10000000d8cdf35610000000c17e981e10000000ad045c641000000136cfe23d10000000e52bc48d10000000c39f023a10000000ad06004f10000000922e2ade100000007b9547e0100000009514a75d100000007b964deb10000000824b107c100000005cafe4d2100000008ea862c01000000062de8df4100000004a26335c100000004a26c5d8100000003dcad9a51000000018b735a0100000008eaa5e8c1000000062e0351e100000003dcc47db100000004482c1e010000000251487e41000000018b85a981000000018b7dee41000000000000000,0x4000200004000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,13],⟨[0],[1]⟩⟩,[(28974,.vote 1 2),(14345,.vote 4 5),(14506,.vote 6 7),(5954,.wait 5 6 5),(12977,.nested 6 7),(21367,.late 1 8),(1877,.slope 5 6)],0x1000000154572d4e10000001189b76281000000107ed1aae1000000106dd2cbe10000000dfc0e5a0100000012f11850610000000e2a7726610000000ebc282c810000000c13fdb2610000000d3af4f6410000000aae6838410000000b8a47eb4100000008da2035410000000a0b1e2d41000000087861492100000008a6ca15810000000780570e4100000006c6b3dcc100000005a040d58100000004b0298ce100000001e0146401000000082be2b1210000000673c2690100000005ea0abf410000000429ed3b4100000002d024144100000001e0180d8100000001e00cd981000000000000000,0x8020020000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,15],⟨[0],[1]⟩⟩,[(29581,.vote 1 2),(21305,.vote 4 5),(2853,.vote 5 6),(14235,.vote 6 7),(5883,.wait 5 6 5),(9854,.nested 6 7),(16289,.late 1 8)],0x100000012100765310000000f33d356310000000e6bf6ff310000000e060d16210000000c7e65e7d10000001045b3e9110000000ca1a383110000000c56edae410000000b064cd5f10000000ab751ef3100000008c91ef8e10000000927386a3100000007ab751e5100000007b645d1810000000680cecbc100000006a40c670100000005c0cfcb810000000533d95e8100000004509cc3010000000398858a91000000017036b20100000006b5a963a10000000412ec61510000000228470e8100000001702f5f010000000170342341000000000000000,0x80080020000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,21],⟨[0],[1]⟩⟩,[(23545,.vote 1 2),(31322,.vote 3 4),(4152,.vote 6 7),(1318,.wait 5 6 5),(12609,.nested 6 7),(20552,.late 1 8),(6501,.slope 5 6)],0x1000000108aecf6a10000000f2a51e0010000000e1dc556410000000ecbb8afc10000000c850790a10000000e885125e10000000a357ebd610000000a57e34be100000007e5f5ea210000000ae888d3f10000000889f986410000000881b8bc0100000005f09cdba10000000a796030a1000000090d14e9a100000007a0c9a2a100000006347e5ba100000006d881f7c1000000052262d96100000004703a8b2100000001c6808a0100000005358af5610000000377ea56810000000370d7600100000001b172038100000002a9b0544100000001c6758d8100000001c67b1881000000000000000,0x20000001000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,23],⟨[0],[1]⟩⟩,[(24655,.vote 1 2),(27514,.vote 3 4),(10052,.vote 4 5),(6444,.vote 6 7),(3915,.wait 5 6 5),(9641,.nested 6 7),(15851,.late 1 8),(1927,.slope 5 6)],0x10000000f3f5ff5210000000e50fa2b510000000d89a23e110000000d5a5ad0410000000bb9a066710000000d749ef0d100000009e99e8ed100000009cf5a6e4100000008199cb73100000009ca024561000000086e72f8a100000007dccb04110000000666c1ac71000000085e74a0c100000007401885c10000000621bc6ac10000000503604fc1000000058d4ab5410000000429f9678100000003784ad691000000016356cc0100000004446e94a100000002ee68ae710000000214f1b74100000001634bcf8100000001634b7941000000000000000,0x20040001004040000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,5,3,31,29],⟨[0],[1]⟩⟩,[(18426,.vote 1 2),(7653,.vote 3 4),(37396,.vote 4 5),(15647,.vote 5 6),(8384,.vote 6 7),(2176,.wait 5 6 5),(3645,.nested 6 7),(6673,.late 1 8)],0x1000000082e50850100000007caa957a10000000778286a0100000007698f120100000006b366f701000000076c7a8a0100000005eea5840100000005ed1544e10000000529e41101000000048be72bc100000003d2d398c1000000047386efc100000003a0612b0100000003cb4bbbc1000000034aa2b8c100000002c9f9b5c1000000024950b2c1000000024950b2c100000001e2b9e1810000000182d16e0100000000ad43780100000002151acbc1000000019896c301000000008832f181000000008830e001000000000000000,0x484800000000000000000000001404000000000800000000300000000200000040000000000,7⟩,
  ⟨⟨[0,0,1,1,5,3,31,31],⟨[0],[1]⟩⟩,[(18839,.vote 1 2),(7546,.vote 3 4),(36421,.vote 4 5),(16625,.vote 5 6),(9862,.vote 6 7),(1665,.wait 5 6 5),(2789,.nested 6 7),(6253,.late 1 8)],0x100000007cc4e7e51000000076e6c826100000007201bf72100000006f159e8210000000668bdc04100000007172c376100000005b15f8961000000058b8d3a2100000004fa01528100000004811e70a100000003d2aff9810000000425c08c21000000038b44e4c100000003edbe17c1000000036a7a93c100000002e7370fc10000000263f38bc10000000263f38bc100000001f4a2d781000000017a067b3100000000c63630010000000138a254c1000000006836778100000000683565c1000000000000000,0x809020000000000000000000000000000005010000000001400000000001400010000004000000000050000000000000c00000000000000,8⟩,
  ⟨⟨[0,0,1,1,5,3,31,35],⟨[0],[1]⟩⟩,[(57412,.vote 4 5),(21294,.late 1 7),(21294,.late 1 8)],0x100000023b264b6010000002123c26f810000001eeff0e2010000001eeff0e2010000001a2d7d0e010000001eeff0e2010000001a2d7d0e010000001a2d7d0e01000000156b093a01000000196269c001000000149ff5ec01000000149ff5ec010000000fdd821801000000156b093a010000001309cf50010000001309cf50010000000fdd8218010000000fdd8218010000000be62192010000000723adbe0100000004c273d4010000000be62192010000000984e7a8010000000984e7a8010000000723adbe010000000723adbe0100000004c273d401000000000000000,0x30000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,39],⟨[0],[1]⟩⟩,[(59302,.vote 4 5),(20349,.late 1 7),(20349,.late 1 8)],0x1000000221cd7e9010000001fab42e5410000001d9076db010000001d9076db01000000190415cd010000001d9076db01000000190415cd01000000190415cd010000001477b4bf01000000184205a00100000013b5a4920100000013b5a492010000000f2943840100000016bde54601000000123184380100000013b5a492010000000f294384010000000f294384010000000b5ef2a30100000006d2919501000000048c610e010000000918c21c0100000006d291950100000006d2919501000000048c610e01000000000000000,0x60000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,43],⟨[0],[1]⟩⟩,[(56472,.vote 4 5),(17216,.late 1 7),(23280,.late 1 8),(3032,.slope 6 7)],0x100000021f17fb8010000001f830596010000001d6ae628010000001d6ae6280100000018e44c98010000001d6ae6280100000018e44c980100000018e44c9801000000145db3080100000017b0d33701000000133c58d001000000130c05b8010000000e856c280100000014ef44a80100000012abf7e0010000001068ab18010000000df4d870010000000efe3be4010000000a77a2540100000006c9e658010000000486999001000000090d33200100000006c9e658010000000486999001000000000000000,0x10000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,47],⟨[0],[1]⟩⟩,[(57377,.vote 4 5),(16407,.late 1 7),(22946,.late 1 8),(3269,.slope 6 7)],0x100000020fc47d7010000001e9f5f7aa10000001c9661dc010000001c9661dc0100000018307be1010000001c9661dc0100000018307be10100000018307be10100000013ca95e60100000016f45917c1000000129ee7a3010000001273063d010000000e0d204201000000165cc38d0100000011f6dd920100000011d72092010000000d713a97010000000e7ad3c1010000000a14edc6010000000698e3f5010000000465ed4e010000000698cdfc010000000465dea801000000000000000,0x10000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,55],⟨[0],[1]⟩⟩,[(64584,.vote 4 5),(9972,.late 1 7),(20287,.late 1 8),(5157,.slope 6 7)],0x1000000195ceb8001000000178bcc8fe100000015fb33f70100000015fb33f70100000012997c6e0100000015fb33f70100000012997c6e0100000012997c6e010000000f37c4e5010000000fb7af7a010000000c55f7f1010000000db18b6f010000000a4fd3e6010000000fb7af7a010000000c55f7f1010000000dc6de6b010000000a6526e20100000008f440680100000007036f590100000005129e4a010000000361bedc0100000005128851010000000361b03601000000000000000,0x4000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,3,31,63],⟨[0],[1]⟩⟩,[(61580,.vote 4 5),(8504,.late 1 7),(22779,.late 1 8),(7137,.slope 6 7)],0x10000001a38a580010000001857c90fe100000016b9a1f70100000016b9a1f701000000133a9e6e0100000016b9a1f701000000133a9e6e01000000133a9e6e010000000fbb9ae50100000010fd1924010000000d7e159b010000000d7e159b0100000009ff12120100000010fd1924010000000d7e159b010000000d7e159b0100000009ff12120100000009ff12120100000006800e8901000000053e904a01000000037f0adc01000000037efc3601000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,5,3,31,95],⟨[0],[1]⟩⟩,[(34379,.vote 1 2),(24334,.vote 4 5),(11699,.vote 5 6),(9564,.wait 5 6 5),(20025,.late 1 8)],0x100000015e990b381000000125f2b17a1000000116fb9bd8100000011090f6b810000000f1923ae0100000014be460c8100000010446f16810000000fddc4c4810000000dedd907010000000c8f3875810000000a6bf78f010000000b63edce810000000940ace801000000081560be0100000006ea16170100000006ea16170100000005becb700100000005becb7001000000049380c90100000008848938c10000000479d6f601000000025696d101000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,3,31,127],⟨[0],[1]⟩⟩,[(7069,.height 0),(66618,.vote 4 5),(26314,.late 1 8)],0x10000001a77a56e010000001a77a81a410000001786cbf0010000001786cbf0010000001495f272010000001786cbf0010000001495f272010000001495f2720100000011a518f40100000011a518f4010000000eb43f76010000000eb43f76010000000bc365f80100000011a518f4010000000eb43f76010000000eb43f76010000000bc365f8010000000bc365f80100000008d28c7a0100000008d28c7a0100000005e1b2fc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,35],⟨[0],[1]⟩⟩,[(65543,.vote 4 5),(5660,.gap 3 5),(253,.both 4 5),(28545,.late 1 7)],0x100000016e6cf515100000015db55f7310000001461f69621000000140683177100000011812229b100000012747f9d210000000fef1eaf610000000fe64910b10000000d605ff0610000000e9355a5910000000b6a6d0c210000000ac7bb2d910000000840c1a821000000091c4b59910000000917b74f61000000068614fb910000000680708c4100000008e917f60100000006615ba6010000000168977d910000000162f30e4100000000163f4791000000000f8a73210000000143de2801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,39],⟨[0],[1]⟩⟩,[(18459,.vote 4 5),(1200,.both 1 2),(8941,.gap 3 5),(17528,.both 4 5),(9875,.late 1 4),(43997,.late 1 7)],0x10000002107caff81000000216cf6ea810000001eed78fd010000001c0c745f4100000019f2219241000000174e76ab01000000153423de0100000013a31fc7810000001188cc300100000013a31b44810000001188c7ad010000000b39c65681000000091f712a0100000023b6b41f710000001b5e4cb98100000018088698c1000000118cc20541000000118cbc618100000009d5874e010000000a83ac23c10000000434ad83010000000434a90001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,43],⟨[0],[1]⟩⟩,[(11118,.vote 4 5),(1063,.successor 1),(1063,.successor 2),(28919,.both 4 5),(57838,.late 1 7)],0x100000029024d7df100000028b15bd201000000262d48d4f1000000224eb4b7a10000001f79b360f1000000249edc0f610000002145040c210000001deb4349110000001a916e982100000014e7907441000000121295c23100000010841f05b10000000d2a50f961000000277f0387b100000021c0c8d1110000001dae76a3b1000000188957ec310000001364467e010000000ced8454010000000a0d5cdbb100000006b38ecf61000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,47],⟨[0],[1]⟩⟩,[(10087,.vote 4 5),(2006,.both 1 2),(29302,.both 4 5),(58605,.late 1 7)],0x100000029d1bbec21000000295be1855100000026cf3e35f100000023af62f16100000020ace35b31000000254ad8c7e100000021c6e66d010000001f287fcd210000001ba48b9241000000159f866be1000000129d0315b10000001118a347a10000000d94ab4cc10000002bd1243ae1000000228fc5f6a10000002254b794110000001929a49d3100000013a61b85010000000d1967ae010000000707e8cfc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,55],⟨[0],[1]⟩⟩,[(22396,.vote 4 5),(25868,.gap 3 5),(51736,.late 1 7)],0x100000022b112b0010000002279e963010000001fccfbcc010000001e5af05a010000001b76d976010000001720b72001000000143ca03c01000000143ca03c0100000011588958010000001a04ce04010000001720b720010000000e747274010000000b905b900100000025952994010000001ddf9734010000001720b72001000000115889580100000015aeabae010000000b905b900100000005c82dc801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,3,63],⟨[0],[1]⟩⟩,[(10679,.height 0),(49568,.vote 4 5),(39753,.late 1 7)],0x1000000238abd5801000000238abd9fa10000001f1965ad010000001f1965ad010000001aa80e02010000001f1965ad010000001aa80e02010000001aa80e02010000001636b657010000001636b6570100000011c55eac0100000011c55eac010000000d540701010000001636b6570100000011c55eac0100000011c55eac010000000d540701010000000d5407010100000008e2af5601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,5,1],⟨[0],[]⟩⟩,[(20203,.height 6),(15582,.vote 1 2),(10631,.vote 4 5),(15438,.vote 5 6),(6289,.both 1 2),(2053,.successor 2),(6289,.both 3 4),(10063,.nested 4 5),(13451,.nested 5 6)],0x100000011e12224310000000e5fac2b610000000d86fc3e4100000010aa7f8f910000000c40ebc0710000000e1b5891b1000000099463b3f10000000c40ebc07100000008987f83210000000b516813a1000000078b9e7921000000078b9e79210000000486fc70810000000a9050a4e100000006ca8545a100000006ca8545a100000003c5e1782100000006ca74cae100000003c5d3bc8100000003c5d3bc8100000001825a40010000000a555ee4310000000750c271b10000000aa1168f9100000006f8afe0710000000750c271b1000000044c27d3f100000006f8afe071000000041170c32100000006ca5953a100000003c5bcd92100000003c5bcd921000000018247f08100000006ca749b1100000003c5d394b100000003c5d394b100000001825a202100000003c5c5d91100000001824f23a100000001824f23a1000000000000000,0x1400008010,5⟩,
  ⟨⟨[0,0,1,1,5,5,2],⟨[0],[1]⟩⟩,[(16029,.vote 1 2),(10496,.vote 3 4),(20114,.vote 4 5),(25740,.vote 5 6),(3064,.both 3 4),(4903,.nested 4 5),(7631,.both 5 6),(12022,.late 1 7)],0x10000000a519dd1f100000009e31b1371000000093a580a0100000008e3fba95100000008d6aefea1000000085e0a58a1000000065d75a4a100000005b4130e710000000586ae656100000004d85026e1000000049adf7ea1000000034060269100000002f2e37f2100000005311a4c4100000004241470f100000002fc68b881000000024d8075d100000002fc583dc1000000024d72ba310000000188edee31000000011b594861000000045a5ca991000000043f464451000000046949dd21000000027dbd27510000000234a28c4100000001d68049b100000000bc30ee610000000234b7120100000000bc40af8100000000bc35b301000000000000000,0x640200000000001840400000c200000040000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,5,5,3],⟨[0],[1]⟩⟩,[(18715,.vote 1 2),(21781,.vote 4 5),(20950,.vote 5 6),(140,.both 1 2),(4456,.both 3 4),(7130,.nested 4 5),(11098,.both 5 6),(15731,.late 1 7)],0x10000000d047cab310000000b8400f0e10000000ad8c0016100000009b27bb541000000099bdba0c10000000a61a7c2c100000007db5129c1000000070630932100000006dc86dd4100000005f471d0f100000005b7be79b100000003d104b761000000038147bec100000005f4778c210000000508da91e100000003a9c9354100000002dbe6ae5100000003a9be38c100000002dbdd869100000001ad9737a10000000137c6fc4100000005f9a410610000000558a32de1000000039818b6e1000000033531e88100000002ac4d03110000000111b9c64100000002ac52be410000000111be5c010000000111b70901000000000000000,0x4908000002e401000880008000,6⟩,
  ⟨⟨[0,0,1,1,5,5,5],⟨[0],[1]⟩⟩,[(4088,.vote 1 2),(11249,.vote 4 5),(9145,.vote 5 6),(10111,.both 1 2),(8226,.both 3 4),(13162,.nested 4 5),(17594,.nested 5 6),(26425,.late 1 7)],0x1000000133a9bbd610000000ecd462f410000000eb74629710000001760a620d100000010b08abf410000000f2b0ff8910000000ac4a8d5d10000001157cfd9410000000bc14bd7110000000f7b6d44f100000009de817ad10000000a6f3dbdb100000005ebe9bb010000000e9bc2874100000008e1e37941000000098f922ff100000004ef4ae951000000098f87337100000004ef41c191000000057ffe047100000001f9505a010000000f7b64b8d100000009de7a5b610000000a6f369e4100000005ebe40841000000098f7c36f100000004ef3899d1000000057ff4dcb100000001f9490701000000098f89a3d100000004ef43c9e10000000580000cc100000001f951fa41000000057ff6e50100000001f94aa741000000026d147661000000000000000,0x202008,6⟩,
  ⟨⟨[0,0,1,1,5,5,7],⟨[0],[1]⟩⟩,[(20256,.vote 1 2),(7749,.vote 3 4),(17582,.vote 4 5),(12415,.vote 5 6),(829,.both 1 2),(4860,.both 3 4),(7776,.nested 4 5),(12103,.both 5 6),(16430,.late 1 7)],0x10000000cfd4a0fd10000000bf3caca710000000b3df53a010000000bcb2a72510000000b35d8a2810000000a46595ba100000007a955d5610000000794502d5100000006ff0102610000000669d1449100000005d484be810000000414c5b351000000037f7bd2210000000762a36bf100000005d49c29d100000003e30f93d100000002ea483a1100000003e30f93d100000002ea483a1100000001bfc332d1000000012a7e9b6100000006ff13bea1000000037f85304100000002ea483a11000000012a7e9b61000000037f97ec81000000012a87f981000000012a87f981000000000000000,0x410003084184020,7⟩,
  ⟨⟨[0,0,1,1,5,5,9],⟨[0],[1]⟩⟩,[(7730,.vote 1 2),(11000,.vote 3 4),(30205,.vote 4 5),(20980,.vote 5 6),(4017,.both 1 2),(803,.successor 2),(3450,.nested 4 5),(7231,.both 5 6),(14584,.late 1 7)],0x10000000e1d9caf110000000bb295a4610000000b83db56310000000e3ab29b010000000b410402010000000ca8fce9a100000008f85630010000000ac365b50100000007ffccb4e100000007665208b10000000521d2a39100000006d0c5b671000000047d11a721000000076e0c37b100000004ef3a12b10000000588ff978100000003686558b10000000489c20eb10000000286519b31000000036860c28100000001c3274a6100000004bacc1af100000002cd4cabb100000004985c30b100000002b656d5c10000000268e37c8100000000f6c312610000000268e3e14100000000f6c3630100000000f6bfb7a1000000000000000,0x880000001a6000480034c000901000,7⟩,
  ⟨⟨[0,0,1,1,5,5,11],⟨[0],[1]⟩⟩,[(17854,.vote 1 2),(9455,.vote 3 4),(30071,.vote 4 5),(20629,.vote 5 6),(2859,.nested 4 5),(5992,.both 5 6),(13139,.late 1 7)],0x10000000d471781410000000bee7a76e10000000b40884a010000000b04fa82a10000000a649a2d610000000bcf2e984100000008df5cc641000000080960ac01000000077be6d98100000005a3efb98100000004d775888100000004d77588810000000430c85d0100000005a3fc0001000000047142e1c1000000043149b6c1000000031e4efae1000000033e8270810000000272083f810000000272083f8100000001b227bb0100000002efd1b7c100000002656fa88100000000cc78e70100000000cc7dda81000000000000000,0x9200000000d300024006980000800,7⟩,
  ⟨⟨[0,0,1,1,5,5,13],⟨[0],[1]⟩⟩,[(7942,.vote 1 2),(11244,.vote 3 4),(29965,.vote 4 5),(18656,.vote 5 6),(4417,.both 1 2),(3794,.nested 4 5),(7951,.both 5 6),(16031,.late 1 7)],0x10000000ef51493110000000c98efd8d10000000c4c5d19410000000fcb7348010000000c79723c010000000d5baedae100000009a13a89a10000000c13dad00100000008fd5212e10000000822062eb100000005a3e0c791000000077dbb8b7100000004eedde121000000082b007bb1000000056ca6dcb10000000615b3ce8100000003beefa4b100000004fce5d6b100000002c63b533100000003bee0120100000001efc7e661000000054c9f29b1000000032dfa5fc100000002a647cb81000000010f4e146100000002a65bf6c1000000010f5e3701000000010f51c1a1000000000000000,0x220000064012031800040,7⟩,
  ⟨⟨[0,0,1,1,5,5,15],⟨[0],[1]⟩⟩,[(18955,.vote 1 2),(10540,.vote 3 4),(28366,.vote 4 5),(17438,.vote 5 6),(3376,.nested 4 5),(7075,.both 5 6),(14250,.late 1 7)],0x10000000e261d79810000000ccdbdf5910000000c11166d510000000bc6ce19a10000000b2d993aa10000000c8e6b5b81000000095f071f8100000008801fdc3100000007fd3c046100000005cff63e510000000502aef9510000000502aef951000000046209c2a1000000061866fb7100000004d2638271000000046ebad84100000003543a65110000000343fdc3710000000276b67e710000000276b67e7100000001b84fe8e100000002d44c49c100000000f169f0e100000000f1786801000000000000000,0x4400001900480d3000100,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,5,5,21],⟨[0],[1]⟩⟩,[(28956,.vote 1 2),(34193,.vote 3 4),(17286,.vote 5 6),(90,.both 1 2),(90,.both 3 4),(97,.late 1 6),(19287,.late 1 7)],0x1000000127a5422c100000010127440e10000000f14c8da210000000d06ddd2f10000000cf0c0c9f1000000104c6a80410000000bfba5bfc100000009e92ff56100000009d89a2ea1000000086eb13b61000000085e1b74a1000000085e1b74a10000000850494f010000000ad65cc7a10000000ac3035fc10000000680774ee10000000672a5294100000004687d1421000000045aaaee81000000045aaaee81000000044f9c6a010000000018e91fc1000000000dd93251000000000dd9325100000000058ce601000000000dd225a100000000058742410000000005874241000000000000000,0x80000,6⟩,
  ⟨⟨[0,0,1,1,5,5,23],⟨[0],[1]⟩⟩,[(30858,.vote 1 2),(30584,.vote 3 4),(22440,.vote 5 6),(70,.both 3 4),(75,.late 1 6),(15973,.late 1 7)],0x10000001013970bd10000000d561713a10000000c81c784810000000c7f78e4810000000ab768a7110000000e4514bba10000000ab2cfffa10000000a5e64d7c100000008e9d3508100000009004c0321000000073527e34100000008f13f5d010000000728419e010000000ab1e5adb100000008e9d57041000000071f53743100000005574336c10000000565b92161000000039a950181000000055af93d010000000391fb7e01000000000abd3cb100000000044aa20100000000044cc1c1000000000000000,0x1000254a984548000,7⟩,
  ⟨⟨[0,0,1,1,5,5,29],⟨[0],[1]⟩⟩,[(43074,.vote 0 1),(36004,.vote 1 2),(3323,.vote 3 4),(3903,.vote 4 5),(1721,.successor 0),(3419,.both 1 2),(1218,.successor 2),(3670,.late 1 6),(3670,.late 1 7)],0x100000005b8148c81000000047d23675100000004141afac100000005f9f195d1000000041bb732610000000571b3eea1000000036b4066e100000004c748ad4100000002e5f7d90100000004830423d100000002bbff380100000003b10575d1000000020cff6a01000000037c846ed1000000020cff6a0100000002bc05bbd1000000013affa60100000002bc05bbd1000000013affa601000000020d04d7d100000000d1ffc401000000020d04d7d100000000d1ffc40100000000d2041be1000000000000000,0x801030302060000,6⟩,
  ⟨⟨[0,0,1,1,5,5,31],⟨[0],[1]⟩⟩,[(36577,.vote 0 1),(40987,.vote 1 2),(6549,.vote 3 4),(4277,.vote 4 5),(3753,.wait 5 6 5),(7857,.late 1 7)],0x100000007025229c100000006640472b100000005fbffd11100000005caa093b1000000055535fbb1000000062187c6c1000000045ff300c10000000452733b7100000003893af8a100000003ab63dbc1000000030edd49a1000000030edd49a1000000024b27dab100000002c07f9001000000024b14f80100000001d5aa600100000001603fc80100000001d5aa600100000001603fc80100000001603fc80100000000ead5300100000000eae44bc1000000000000000,0x100008080c000,5⟩,
  ⟨⟨[0,0,1,1,5,5,37],⟨[0],[1]⟩⟩,[(20404,.both 1 2),(1221,.successor 2),(16883,.nested 4 5),(21904,.late 1 4),(800,.late 1 5),(38787,.late 1 7)],0x100000026484e74610000001d161814210000001c7d9f8c8100000028a508f4810000001c792397a10000001c7d9b110100000012b2ed48010000001c791dfd410000001290010fc10000001cd077bea100000012d5e44c0100000012d5dd92c1000000093b0fd90100000028e0091ec10000001bb12a0cc10000001bb123538100000010f4f0d2a10000001bb128d1c100000010f4f5668100000010f4efcc2100000008ab68f20100000016080ef8810000000c3d5fdc210000000c3d5a41c100000004e557b6810000000c3d5ed5a100000004e55b600100000004e556e481000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,5,39],⟨[0],[1]⟩⟩,[(16285,.gap 3 5),(18603,.nested 4 5),(17444,.successor 5),(6969,.late 1 4),(40698,.late 1 7)],0x10000001fb441d7410000001eb43d43610000001c3d2e2a810000001f2f9c04210000001c964ea221000000150cbac5410000001195a7188100000014ca676681000000115353b9c100000014ca6b100100000011535938010000000a6535880100000007cbe826010000001c964ea2210000001763b2f3c1000000115353b9c10000000cfe7e562100000011535938010000000cfe82ea0100000007cbe8260100000005329ac4010000000cfe7e56210000000532971a8100000005329ac401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,5,45],⟨[0],[1]⟩⟩,[(16503,.height 1),(5377,.height 4),(11399,.wait 1 2 1),(18875,.nested 4 5),(47846,.late 1 7)],0x10000002e72c282e100000021bd8c52810000001ff06902c10000002a046dcdf10000001d10f2d0010000002a27e241610000001b453e7c8100000025b98d8c710000001865c849c10000001d10f9c9c1000000101d7eb5810000001865d2c0610000000bd29e74010000002dd5e6c8d10000001d51d316c10000002377dad62100000015765cb3a10000001d51dd8d61000000100aa7b6010000001576656bd10000000ab1c5240100000010305545710000000679b838810000000679bf3241000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,5,47],⟨[0],[1]⟩⟩,[(463,.wait 1 2 1),(30627,.nested 4 5),(15313,.successor 5),(53597,.late 1 7)],0x10000002a2a5ce201000000284472a8e1000000258c20f4c100000026ca1d3b21000000223a5e810100000025dbd18df10000001fd7c3ce81000000227b91e7110000001c86015ac1000000158ff39461000000111d2f408100000011416840510000000cd5e28601000000227bb2dc910000001c861271c10000001ca7e13e6100000015648d602100000011417a8fd10000000cd5f12c010000000cf2eb9241000000088ea0c801000000088e9d1e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,5,53],⟨[0],[1]⟩⟩,[(361,.height 1),(12912,.height 3),(22108,.both 1 2),(10242,.successor 2),(8858,.gap 3 5),(2324,.late 1 4),(43194,.late 1 7)],0x100000026c7adda210000001c024f70010000001c02513601000000241635c6610000001950e001010000001c02504d81000000113cec90810000001950df18810000000e8b89190100000025209e01210000001777e676010000001777e519410000000c80830e0100000027c46dd12100000019c73c4c0100000019c73aef410000000e7b5eea010000001ea35fe94100000012ccd0140100000012cccef16100000009a7949c010000000d76ab7f610000000562ab74010000000562aa8b81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,5,55],⟨[0],[1]⟩⟩,[(16454,.vote 1 2),(27849,.gap 3 5),(55697,.late 1 7)],0x10000002558f76c01000000238f368c2100000020add87e81000000223c3341010000001d911ba6810000001a74502881000000143ad6788100000015c9313b01000000111e19a0810000001d911ba68100000018e5fcb901000000111e19a0810000000c72fab3010000002875d364c10000002029258c0100000018e6040c0100000012ac8309010000002029258c010000001757acf30100000012ac8309010000000c730206010000000639885601000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,5,5,61],⟨[0],[1]⟩⟩,[(15097,.height 0),(3565,.height 1),(25139,.wait 1 2 1),(56200,.late 1 7)],0x10000002ce0b9fb1100000022d5bf55c10000001f5d189bc100000032508efe810000001f6779780100000027abb7d74100000019c902660100000029fbec43b1000000191f94600100000029fbec43b1000000191f9460010000002171b0d4e100000012d7af480100000029fbec43b1000000191f9460010000002171b0d4e100000012d7af48010000002171b0d4e100000012d7af4801000000186177a4110000000c8fca300100000006f1625341000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,5,63],⟨[0],[1]⟩⟩,[(12296,.height 0),(41932,.vote 1 2),(45772,.late 1 7)],0x100000028ec61200100000023ced6ab810000001eb148d8010000001eb148d8010000001993bcb40100000023ced4fc010000001993bcb4010000001993bcb40100000014763090010000001993bcb401000000147630900100000014763090010000000f58a46c010000001993bcb401000000147630900100000014763090010000000f58a46c0100000014763090010000000f58a46c010000000f58a46c010000000a3b184801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,1],⟨[0],[]⟩⟩,[(14233,.height 6),(31721,.vote 1 2),(12099,.vote 4 5),(19479,.vote 5 6),(548,.both 1 2),(4296,.both 3 4),(8003,.both 4 5),(9621,.nested 5 6)],0x10000000cb45b5de10000000b59c6bbf10000000a213f0c7100000009cae244c100000008c2fd72810000000a0f7e95010000000748a7e28100000007372d7511000000062f490ea100000006874c7ec1000000052772ce31000000041f8f95310000000317ac066100000004a371d2510000000293adbe510000000293bc04410000000107e69801000000078cda65e10000000601a4ac7100000005ab47e4c10000000527565e81000000056bf0e90100000003ad00ce81000000039b86611100000003179546a1000000036f98b6c10000000293b25231000000018bcf19310000000107ded6610000000293a946910000000107d799e10000000107e30501000000000000000,0x300008002200000200,5⟩,
  ⟨⟨[0,0,1,1,5,7,2],⟨[0],[1]⟩⟩,[(20234,.vote 1 2),(11424,.vote 3 4),(16188,.vote 4 5),(32434,.vote 5 6),(1905,.both 3 4),(3549,.both 4 5),(4266,.nested 5 6),(10002,.late 1 7)],0x100000009835a13d1000000094b21dc2100000008ac35b83100000007d9941e3100000007ded5ff8100000007fa2ad991000000062ada7391000000057e4f4dd100000005379d8f0100000005060691310000000459092d3100000003980ecd110000000305696e210000000351100661000000022c87f771000000022c8aaf81000000014837700100000002e20cac2100000002e73c403100000002bdf83f8100000001ae186b91000000015ef73f0100000001247e95310000000074fa8e21000000015f08952100000000750222c10000000075044fa1000000000000000,0x20200000000000000024082000000000400000000008000,7⟩,
  ⟨⟨[0,0,1,1,5,7,3],⟨[0],[1]⟩⟩,[(21794,.vote 1 2),(11380,.vote 3 4),(14845,.vote 4 5),(23156,.vote 5 6),(3193,.both 3 4),(5949,.both 4 5),(7152,.nested 5 6),(12531,.late 1 7)],0x10000000b36a971510000000ab339dbc10000000a4732e23100000008e6124eb10000000968157181000000091cc13d9100000007066e219100000005e52a225100000005e7d8d0010000000594a74ab100000004ebd8d1b100000003a8643291000000032bbe6b2100000004604607a10000000275ebd5310000000275e73a410000000133c9f20100000004de2621310000000498eda98100000002d12b5291000000024c7afa0100000001ea5ff4b100000000c42a8721000000024c6e142100000000c425ebc100000000c4223ca1000000000000000,0x80000000204200001000400,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,5,3,21,87,0,0,0,0,0] [0,0,1,1,5,7,3,0,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.join (Vetted.all validated4) (Vetted.all validated5))) (Vetted.join (Vetted.all validated6) (Vetted.join (Vetted.all validated7) (Vetted.all validated8)))) (Vetted.join (Vetted.join (Vetted.all validated9) (Vetted.join (Vetted.all validated10) (Vetted.all validated11))) (Vetted.join (Vetted.all validated12) (Vetted.join (Vetted.all validated13) (Vetted.all validated14))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated15) (Vetted.join (Vetted.all validated16) (Vetted.all validated17))) (Vetted.join (Vetted.all validated18) (Vetted.join (Vetted.all validated19) (Vetted.all validated20)))) (Vetted.join (Vetted.join (Vetted.all validated21) (Vetted.join (Vetted.all validated22) (Vetted.all validated23))) (Vetted.join (Vetted.join (Vetted.all validated24) (Vetted.all validated25)) (Vetted.join (Vetted.all validated26) (Vetted.all validated27)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated28) (Vetted.join (Vetted.all validated29) (Vetted.all validated30))) (Vetted.join (Vetted.all validated31) (Vetted.join (Vetted.all validated32) (Vetted.all validated33)))) (Vetted.join (Vetted.join (Vetted.all validated34) (Vetted.join (Vetted.all validated35) (Vetted.all validated36))) (Vetted.join (Vetted.all validated37) (Vetted.join (Vetted.all validated38) (Vetted.all validated39))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated40) (Vetted.join (Vetted.all validated41) (Vetted.all validated42))) (Vetted.join (Vetted.all validated43) (Vetted.join (Vetted.all validated44) (Vetted.all validated45)))) (Vetted.join (Vetted.join (Vetted.all validated46) (Vetted.join (Vetted.all validated47) (Vetted.all validated48))) (Vetted.join (Vetted.join (Vetted.all validated49) (Vetted.all validated50)) (Vetted.join (Vetted.all validated51) (Vetted.all validated52)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H2_R1_H3_R1.H2 := by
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
