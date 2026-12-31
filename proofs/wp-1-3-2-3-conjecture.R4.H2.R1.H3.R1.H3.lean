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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,5,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,29],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,5,7,3,0,0,0,0,0,0] [0,0,1,1,5,7,29,21,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,5,7,3],⟨[],[0]⟩⟩,[(19227,.height 7),(17246,.vote 2 3),(15430,.vote 5 6),(13937,.vote 6 7),(4548,.both 2 3),(5803,.both 4 5),(10812,.both 5 6),(12997,.nested 6 7)],0x10000001166cccd710000000f6cd011410000000df4d447a10000000cc3968b910000000db250ea510000000bd5efd3110000000c33698131000000090d0794310000000a1f2f21e1000000085aca456100000009098a801100000006f64e7e1100000005c1d00e01000000042d63a701000000064426dbe1000000037b391f31000000037b2ca25100000001647bc40100000006f63ffe1100000006f63ea511000000042d566631000000042d56f961000000037b19141100000001646c1f01000000037b30579100000001647ebb61000000016474bde1000000000000000,0x400000,4⟩,
  ⟨⟨[0,0,1,1,5,7,5],⟨[],[0]⟩⟩,[(10331,.height 4),(10331,.height 5),(18596,.height 7),(26976,.vote 2 3),(3043,.vote 5 6),(2386,.vote 6 7),(20071,.both 2 3),(8265,.nested 6 7)],0x100000019d684554100000016845d492100000010bea1d9110000000ec3e4e2c10000001bb9ae24d10000001113063d210000001145a250210000000a2597ab61000000146148fec10000000b4d28cdc1000000140a3965c10000000aca9168410000000dd966c0b1000000062c4679e10000000a6426890100000005c5dc850100000005c5dc8501000000024f25020100000013d8c1d2c10000000ae6c36cc10000000da7ef2db10000000648787e610000000d50df94b100000005c5e118e100000008479f70a1000000024f28ab8100000005c5dc8501000000024f250201000000024f250201000000000000000,0x10000,5⟩,
  ⟨⟨[0,0,1,1,5,7,7],⟨[],[0]⟩⟩,[(6732,.height 4),(6732,.height 5),(12118,.height 7),(30092,.vote 2 3),(18157,.vote 5 6),(7703,.vote 6 7),(13080,.both 2 3),(5386,.nested 6 7)],0x1000000128036f28100000010563d32c10000000c933675010000000b49086e81000000134dc705010000000cca5733810000000ceb476d810000000846a6f3810000000e74d6cb8100000009074e56010000000cd72db9810000000786138fc100000008db4844810000000483a72b0100000006c56fc40100000003c305340100000003c3053401000000018135480100000007861cb7810000000483ae7e0100000003c30e5bc100000001813c9b0100000003c305340100000001813548010000000181354801000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,1,5,7,9],⟨[],[0]⟩⟩,[(10778,.height 5),(10778,.height 6),(10778,.height 7),(36213,.vote 2 3),(15870,.vote 5 6),(3947,.vote 6 7),(11634,.both 2 3)],0x100000018f6d72d2100000015f8d5b2a100000011febea1810000000fc6fa3c21000000157e0ca4210000000fa8b1960100000012aa1640b10000000d5e47f98100000013f70de8e10000000d5e625f010000000da1e1a741000000086e8702010000000c2b53aa2100000006af312f810000000807bd88010000000605ce2601000000039d154a010000000268b8dc010000000c6d6ad3c1000000073a1d61410000000c85ff7491000000073a2a94010000000667b713410000000268b8dc010000000268b8dc01000000000000000,0x200001000,5⟩,
  ⟨⟨[0,0,1,1,5,7,11],⟨[],[0]⟩⟩,[(8103,.height 5),(8103,.height 6),(8103,.height 7),(47343,.vote 2 3),(17427,.vote 5 6),(7311,.vote 6 7),(3610,.both 2 3)],0x10000001584a47061000000134b368cc100000010067cd4210000000dbde032410000000f1e87be510000000bc5c5e10100000010d7e2dbe10000000cd60c0d410000000e36b399510000000addf1bc01000000090434e7410000000656cd0301000000081c60c241000000056ef8de010000000609864c01000000048724b90100000002b77c6f0100000001cfa84a01000000067f3f0a41000000056ef8de0100000001cfa84a0100000001cfa84a01000000000000000,0x400200,5⟩,
  ⟨⟨[0,0,1,1,5,7,13],⟨[],[0]⟩⟩,[(13367,.height 5),(13367,.height 6),(13367,.height 7),(19825,.vote 2 3),(13338,.vote 5 6),(26735,.both 2 3)],0x10000001ba2d7bd710000001acd18ff01000000123bce3d1100000010f59efc410000001d641eb37100000012ab2acc0100000017b9c15c210000000de24759610000001af97b2c810000000ef054520100000013dc1ff96100000009f58d8c0100000011717c727100000007782a290100000009f58d8c0100000007782a2901000000047b4c7f0100000002fcddaa0100000012ef16e07100000008f698fe010000000ae586fb6100000002fcddaa0100000002fcddaa01000000000000000,0x40000,4⟩,
  ⟨⟨[0,0,1,1,5,7,15],⟨[],[0]⟩⟩,[(9996,.height 5),(9996,.height 6),(9996,.height 7),(29841,.vote 2 3),(16854,.vote 5 6),(4673,.vote 6 7),(18643,.both 2 3)],0x100000016232a4c510000001554314ca10000000f20d4c7710000000e03739ae1000000165eba0cb10000000e85d79401000000138b50d9a10000000c3a9327e100000014efa0ffb10000000cbcf721010000000e870f02e100000007d1ea3c010000000d13a05761000000065e7b9081000000077295f0010000000595f074010000000359f6ac01000000023bf9c80100000006b3ed5801000000023bf9c801000000023bf9c801000000000000000,0x80,5⟩,
  ⟨⟨[0,0,1,1,5,7,21],⟨[],[0]⟩⟩,[(15217,.height 6),(21784,.height 7),(34045,.vote 2 3),(8212,.both 2 3),(14175,.both 4 5),(6567,.successor 5)],0x10000001ae71b768100000017278c6d11000000152c88ec310000001223f395a1000000198a95d5f100000012b518126100000010b5aad3c10000000b567a86c10000001146cfd1710000000b5678517100000015e6a9b1a10000000f4e3eb5910000000da2ea7f410000000880cf2f010000000b56754c01000000051a228b610000000880ccaa710000000366b946010000000da2e779d10000000880ccaa7100000007128469810000000366b946010000000366b74261000000000000000,0x80000,4⟩,
  ⟨⟨[0,0,1,1,5,7,23],⟨[],[0]⟩⟩,[(12389,.height 6),(21225,.height 7),(38647,.vote 2 3),(7460,.both 2 3),(12878,.both 4 5),(5966,.successor 5),(1435,.slope 6 7)],0x1000000182c37430100000014c47cc35100000012f7ea10a10000001036690141000000173405e6a100000010feb347510000000ee99a6d010000000a0854a8010000000f6c497f410000000a085404e100000013c42669210000000d80fa13a10000000c342798010000000752e65d810000000a4cccd20100000004a28dcec100000007b993c271000000031704000100000007b993c271000000031704000100000003170bcec1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,29],⟨[],[0]⟩⟩,[(16906,.height 6),(27070,.height 7),(28955,.vote 2 3),(21988,.wait 2 3 2),(5082,.slope 6 7)],0x10000001fdaff9f810000001d65eab3810000001590a7e881000000131b92fc810000001df2ff170100000013902d818100000019b9e465010000000f6f8cae010000001b0b7449010000000f6f8cae010000001b0b7449010000000f6f8cae0100000014c2c365810000000addea690100000009d453b001000000075f3ec401000000075f3ec40100000004ea29d8010000000cbf6ca30100000004ea29d801000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,5,7,3,0,0,0,0,0,0] [0,0,1,1,5,7,29,21,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.all validated1)
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,5,7,3,0,0,0,0,0,0] [0,0,1,1,5,7,29,21,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,5,7,3,0,0,0,0,0,0] [0,0,1,1,5,7,29,21,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.split [.leaf ⟨[0,0,1,1,5,7,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,3,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,7,5],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,7,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,7,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,9,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,73],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,93],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,21],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,29],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,93],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,13,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,29],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,21,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,85],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,93],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,21,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,29,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,11],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,21],false⟩ [⟨[0,1],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.leaf ⟨[0,0,1,1,5,7,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,7],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,5,7,9,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,7,9,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,73],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,75],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,77],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,93],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,111],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,9,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,11,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,7,11,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,75],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,111],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,11,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,5,7,13],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,5,7,15,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,7,15,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,111],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,15,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,5,7,21],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,5,7,23,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,7,23,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,87],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,119],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,23,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,29,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,21],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,5,7,3,0,0,0,0,0,0] [0,0,1,1,5,7,29,21,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,5,7,3,2],⟨[0,1],[]⟩⟩,[(9935,.height 7),(19528,.vote 1 2),(14557,.vote 4 5),(21074,.vote 5 6),(14221,.vote 6 7),(2668,.both 3 4),(4970,.both 4 5),(5975,.nested 5 6),(7071,.nested 6 7)],0x10000000ab15229a10000000992d97a610000000741591f3100000008525a22b1000000091940a84100000007796e764100000005bd7b1de10000000666b8b0c100000005ab46a4010000000570f3069100000003fd89642100000003d74015c100000004cd07c2a1000000033355eed1000000033362d78100000001eb9fb6810000000590341da100000004cd0f3b2100000003cffbd92100000003335c289100000002e17834610000000199b3a2f100000002e169e0e10000000199a7b2b10000000199b49b6100000000a3e12001000000072bfbf9a1000000065f73da610000000570e512b10000000497f9664100000003d73430c100000003335f169100000001eb9cb5c100000002e16462a10000000199a31ed10000000199b0078100000000a3dd768100000003cffe006100000003335df3f1000000025a72478100000001eb9bcd410000000199b56e5100000000a3e1c8c10000000199a97e1100000000a3d83bc100000000a3e28f81000000000000000,0x7318393858c00000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,3,3],⟨[0,1],[]⟩⟩,[(9533,.height 7),(22058,.vote 1 2),(14892,.vote 4 5),(21205,.vote 5 6),(12464,.vote 6 7),(2560,.both 3 4),(4769,.both 4 5),(5733,.nested 5 6),(6785,.nested 6 7)],0x100000009e1804d11000000092fadca9100000006f63126d100000007fc26541100000008bb027241000000072c02e441000000058205f37100000006246ab06100000005708c5f810000000538961aa100000003d4338dd100000003af776a21000000049b524eb100000003123446e100000003123d09e100000001d7bd61810000000556801141000000049b42c5d100000003a86e789100000003122754d100000002c39512b100000001891694e100000002c3931871000000018914ef0100000001891db201000000009d3de801000000061d78429100000005388fc01100000004686c504100000003af73106100000003123d6ea100000001d7bdb22100000002c39896b100000001891982e100000001892245e1000000009d41918100000003a871fc9100000003122a42d1000000024206d30100000001d7ae5be100000001891982e1000000009d3a8f21000000018917dd01000000009d393da1000000009d404001000000000000000,0x1ccc3966a6000000000000000000000040000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,3,5],⟨[0,1],[]⟩⟩,[(2950,.height 3),(9292,.height 7),(33204,.vote 1 2),(16854,.vote 4 5),(15502,.vote 5 6),(7092,.vote 6 7),(1115,.both 1 2),(2748,.both 4 5),(4397,.nested 5 6),(6845,.both 6 7)],0x10000000aa93bfc01000000099b13a84100000009390a44610000000892af64610000000997f10f41000000077aded381000000074ff9b68100000006983e3b6100000006a7f636c1000000059affd08100000004cf728c0100000003f4f5daa100000004f21d4151000000034c184411000000034c18ab3100000001fa7a0b6100000005b1ab140100000004f20c93f100000003da3c67d1000000034c0a5e4100000002f7a1613100000001a6065ea100000002f79be2f100000001a601cac100000001a60231e100000000a8ce772100000005ed01f0c1000000059b0e4c510000000458589e7100000003f5045ee10000000404bc5a41000000034c2d2f9100000002809feb1100000001fa8a754100000002f7b1dbf100000001a6141a4100000001a614816100000000a8dd1d21000000034c08666100000001fa6d078100000001a60466c100000000a8d03b0100000001a5ffd2e100000000a8cc918100000000a8cce401000000000000000,0x2820203ab58000000000454000002030c861000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,5,7,3,7],⟨[0,1],[]⟩⟩,[(8805,.height 7),(33728,.vote 1 2),(14882,.vote 4 5),(17561,.vote 5 6),(6691,.vote 6 7),(2239,.both 3 4),(4171,.both 4 5),(5014,.nested 5 6),(6909,.both 6 7)],0x100000008ab9abf1100000007e6ca8d5100000006598e703100000006fbbdb87100000007a05a80510000000628a4dc510000000506aed931000000055f2d33e100000004e11abd110000000490effd51000000037403d0f10000000339205081000000040770660100000002af9db70100000002afa59db1000000019c95996100000004b67fd3a1000000040765b84100000003344dc1c100000002af94d0e1000000026ae0a9910000000157d09a01000000026ae21fa10000000157d1d1b10000000157d9b86100000000898c15210000000490c759610000000338fcdf6100000002af85b361000000019c7c1121000000026acc26a10000000157bf82310000000157c768e100000000897d6f2100000002af905471000000019c8492010000000157cc1d9100000000898132e10000000157cd55410000000089822c410000000089887e61000000000000000,0xecd9800000000000198c00000000003a8750ed4a0000000000,8⟩,
  ⟨⟨[0,0,1,1,5,7,3,9],⟨[0,1],[]⟩⟩,[(8475,.height 7),(29217,.vote 1 2),(5279,.vote 3 4),(17499,.vote 4 5),(20339,.vote 5 6),(6544,.vote 6 7),(223,.successor 3),(2441,.both 4 5),(3905,.nested 5 6),(6078,.both 6 7)],0x1000000095c63ec91000000089902b5b100000007bfcd39c100000007c4256e2100000008e458dbc100000006f29a03010000000604c8933100000005db487a2100000004539ad79100000003ce6f82010000000408c599d1000000038394e5e100000003f40d7dc100000002edb40e91000000020cb7a12100000001c1d2484100000004c6838541000000044c8469d1000000039d92883100000002ed9f338100000001f3b973b10000000176d286910000000257c022f10000000176e0423100000000e0e5ba610000000095f5a4c100000005ab91d1a1000000044fc89da10000000361f72dd1000000038371e72100000001fbe9d93100000001c1b3f7a10000000176cdf2b10000000095e6fec1000000024320220100000001c1bceae10000000095e5fa210000000095f0f6a1000000000000000,0x1dac72d3000140000000080c99320800000002001a63934c100000000000000000040000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,3,11],⟨[0,1],[]⟩⟩,[(7623,.height 7),(29307,.vote 1 2),(5399,.vote 3 4),(17273,.vote 4 5),(21147,.vote 5 6),(8166,.vote 6 7),(81,.successor 3),(2162,.both 4 5),(3458,.nested 5 6),(5383,.both 6 7)],0x1000000089497b34100000007e0de0f710000000711e4d9b1000000072b593ff10000000812eec901000000066360450100000005637ba4e10000000565514d6100000003dbc4b7e10000000365cf62b100000003aad563a10000000344d469210000000394792f3100000002b96f8d3100000001d77ec51100000001a9252e210000000441b6e23100000003ea6ae7b10000000347ad2d3100000002a885586100000001c378d1a1000000015c9ea8810000000219e7fed1000000015cba1fc100000000cde5d7b100000000922da36100000003d192e5d1000000031c9abfe1000000018e4b7f01000000014bfd74c10000000084c9e7610000000200d03c01000000018e3d09c10000000084b7b0410000000084cda941000000000000000,0x2200074c396980205000000000100190c9a6000000000040034c3a9da7494000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,5,7,3,13],⟨[0,1],[]⟩⟩,[(6862,.height 6),(2755,.height 7),(31108,.vote 1 2),(6175,.vote 3 4),(18571,.vote 4 5),(21134,.vote 5 6),(6721,.vote 6 7),(2567,.both 4 5),(4107,.nested 5 6)],0x10000000a121c03b1000000091c5724f10000000884044ea1000000084568b4610000000974862901000000074e3c23010000000689e46851000000062882c52100000004a7a0d1f10000000400b31ce10000000458ce98f100000003b1e0e3e10000000428312d4100000003144293b10000000227bf8f0100000001d8ed5601000000052da192c100000004973358b100000003eb3944410000000314521f61000000020d82cfd1000000018a22e2d10000000276aa7b71000000018a2776b100000000ec76ab01000000009da4720100000003c480675100000003b1f0fd2100000002310f09f100000001d8f38de1000000018a2776b1000000009da4720100000001d903a721000000009daaa9e1000000009dae5361000000000000000,0x1d98cd30008000000064c9a80000000001a61c9a608000000000000002000000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,3,15],⟨[0,1],[]⟩⟩,[(2923,.height 6),(5524,.height 7),(30475,.vote 1 2),(5614,.vote 3 4),(17811,.vote 4 5),(21448,.vote 5 6),(7148,.vote 6 7),(2314,.both 4 5),(3702,.nested 5 6),(3040,.both 6 7)],0x1000000093392ac210000000862c615a100000007af88b1f100000007a09b2e7100000008a649bc0100000006c2f2620100000005eb9b0be100000005c08788c1000000042c0791a100000003a24ceb4100000003fe884da1000000037b322d4100000003d2a3293100000002e6adb6d100000001f7e47c0100000001c400b20100000004b4c29d81000000042d44a6210000000391f132b100000002d69aee7100000001e245d7e100000001734a6591000000023ef24aa10000000173538d5100000000db989a01000000009aebc4010000000354d878c100000001aa6ee1410000000163604cd1000000008e292a0100000001aa5cfac1000000008e1c8d41000000008e23e041000000000000000,0x400e9864d3000100000000812326980000000080d30e4d30400000001000000000020000000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,3,21],⟨[0,1],[]⟩⟩,[(4590,.height 6),(4311,.height 7),(31882,.vote 1 2),(4719,.vote 3 4),(15621,.vote 4 5),(25024,.vote 5 6),(8997,.vote 6 7),(2375,.both 3 4),(440,.successor 4),(2040,.nested 5 6)],0x100000009cb4a266100000008e0372a1100000008f4c6fd21000000084ba988210000000831255ab100000006bbb9a6b100000006ca4dcc61000000060401a36100000006f0073d1100000005e0c7ec310000000531b7b701000000044e3cda0100000003485c37a100000002248d13c10000000396800831000000024ce9b801000000046ed0d911000000042337f92100000002dc3cd9b1000000026d7998610000000301f3161100000001cb440581000000022486ab210000000100b1ce6100000001cb3c02b100000000dd801a01000000037a06d51100000002d9879131000000022a775c0100000001b5bc8c01000000016cbfc7310000000091e98401000000016cbfc7310000000091e984010000000091e31b61000000000000000,0xc980201a80000000006100002000000c98402406980004000400000000008000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,5,7,3,23],⟨[0,1],[]⟩⟩,[(4207,.height 6),(3641,.height 7),(30875,.vote 1 2),(4341,.vote 3 4),(18773,.vote 4 5),(24114,.vote 5 6),(9290,.vote 6 7),(2177,.both 3 4),(713,.successor 4),(1870,.nested 5 6)],0x100000008633a14a10000000794a5a0f100000007b9363061000000072ff43fe100000006f42bf25100000005afaca85100000005bd0923210000000519070da100000005cdee287100000004e70d82410000000446959f810000000387d3650100000002f064d39100000001e4f1c94100000002f12a3b8100000001d4cea60100000003dae9227100000003b9147461000000027ba98fd10000000227e0a821000000028c8753f100000001789e2f4100000001e4f1ece100000000d97ed9a1000000017895340100000000a78aa001000000029ca852410000000191338501000000014e4fab810000000085b96601000000014e58d3410000000085c0b9010000000085b989a1000000000000000,0x188c000c980000000000c0c00020000000001c470810064c00020000208000000082000000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,3,29],⟨[0,1],[]⟩⟩,[(5013,.height 6),(2785,.height 7),(29839,.vote 1 2),(5027,.vote 3 4),(21273,.vote 4 5),(24799,.vote 5 6),(9035,.vote 6 7),(2228,.nested 5 6)],0x100000008d74c4c01000000080821a10100000008005d1a8100000007610134810000000847797301000000068944ef010000000649869301000000059a3b160100000004db000201000000040bd55701000000048b520f0100000003bc27640100000002a5469181000000022dc1a501000000022dc1a50100000001de13b201000000044bfa3d0100000003bc276401000000031ccb7e01000000027d6f98010000000213325401000000018e65bf01000000018e65bf0100000000ef09d90100000000ef09d901000000009f5be601000000025d906a0100000001de13b201000000009f5be601000000009f5be601000000000000000,0xd3092000000000004861200000000034c18698000000000000000000200000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,3,31],⟨[0,1],[]⟩⟩,[(4799,.height 6),(2666,.height 7),(29817,.vote 1 2),(4825,.vote 3 4),(21339,.vote 4 5),(24905,.vote 5 6),(9516,.vote 6 7),(2133,.nested 5 6)],0x1000000087700cec100000007b0af278100000007a96ca2410000000710dfe64100000007ecf573c10000000641ceddc10000000604c84ec1000000055cf9ef0100000004a5e816c100000003df966f810000000459a1b8c100000003935011810000000288561f010000000215ec92010000000215ec920100000001c9a63401000000041d649441000000039359394100000002facaa88100000002623c17c100000001fc854641000000017d6469e1000000017d5fd60100000000e4d31a0100000000e4d31a0100000000988cbc0100000001c9a9dd8100000000988cbc010000000098906581000000000000000,0x6983090000000000002430d30000000000698386982000000001000000000021200000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,3,39],⟨[0,1],[]⟩⟩,[(3688,.height 6),(6653,.height 7),(40785,.vote 1 2),(21658,.vote 4 5),(13944,.vote 5 6),(470,.successor 2),(3436,.both 3 4),(6401,.both 4 5),(2965,.successor 5)],0x10000000962a50e91000000084f756551000000069ab08e9100000007b31fc5d100000007c72b8d0100000006212b530100000004f41b19f100000005aa402861000000050f0794510000000538876fd1000000035a854cd1000000034c1609a100000005c5428f1100000003b5a1e5b100000003b5ad7741000000020f929801000000047b15cc8100000004670205d100000002d50d930100000002c7a6206100000002bf711fd1000000013c8371a100000003b5ade4f1000000020f92f361000000020f9c976100000000d307700100000003b5ade4f1000000020f92f361000000020f9c976100000000d3077001000000020f9cf2c100000000d307b92100000000d30f6f81000000000000000,0x4000004c500000000000060000008000031d8a000000000000000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,5,7,3,47],⟨[0,1],[]⟩⟩,[(4170,.height 6),(5969,.height 7),(38864,.vote 1 2),(6844,.vote 3 4),(23946,.vote 4 5),(14522,.vote 5 6),(3884,.both 4 5),(1799,.successor 5)],0x10000000a71db1ac1000000094fc6d9c1000000089a88d22100000008d620682100000009a89b85010000000764730301000000068638554100000006862cc681000000050c72720100000004a9024a610000000431ba13c100000003ba683b8100000005e71a1e810000000431b25f41000000031b5d4801000000025485f60100000004ff8f9901000000051bb0782100000003aa03130100000003430ad48100000001dd2e56610000000165e2458100000003ba5cacc100000002547c54610000000165e9fa0100000000ee9bfc0100000002547c546100000000ee9bfc0100000000ee944781000000000000000,0x8000001840000000000040000000000018230000000000000000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,3,55],⟨[0,1],[]⟩⟩,[(3145,.height 6),(4902,.height 7),(32706,.vote 1 2),(3689,.vote 3 4),(24607,.vote 4 5),(19390,.vote 5 6),(3174,.vote 6 7),(1172,.successor 2),(2929,.both 3 4),(2528,.both 4 5),(1757,.successor 5)],0x100000008bd15cfa100000007fe8c937100000006d28f98e1000000074a94fce1000000074aa1c3d100000005e2b717d10000000525e6b7a1000000052ec101a100000005f2d0bc71000000056c75f981000000042d28a60100000003c6d7d60100000003ddbb78110000000275dd4c410000000383bd8601000000021be0020100000003c6cc8f71000000036ccfa3e1000000025eec69d10000000204f0fea100000002a606ae710000000150fd29010000000275d2c5e1000000010df150a100000001c1d82f0100000000b3f5560100000001c1d82f0100000000b3f5560100000000b3eacfa1000000000000000,0xa000300000000001800000000000c0000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,3,63],⟨[0,1],[]⟩⟩,[(4029,.height 6),(4029,.height 7),(33190,.vote 1 2),(5941,.vote 3 4),(27853,.vote 4 5),(21861,.vote 5 6),(3098,.vote 6 7)],0x100000009ab62bb0100000008c4d82d010000000901698c01000000081adefe010000000901698c0100000007345470010000000734547001000000064dc9e20100000005da849b0100000004f3fa0d0100000005673f54010000000480b4c60100000003d3ccdb810000000326e4f1010000000326e4f10100000002b39faa01000000039a2a38010000000326e4f10100000002b39faa0100000002405a630100000001cd151c010000000159cfd50100000002405a63010000000159cfd5010000000159cfd50100000000e68a8e0100000000e68a8e01000000000000000,0x40000000000002000000000000000c1200000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,3,67],⟨[0,1],[]⟩⟩,[(8142,.height 3),(33333,.height 7),(5280,.successor 1),(7443,.gap 3 6),(15585,.gap 4 6),(12468,.nested 5 6),(17748,.successor 6)],0x100000021adccc9410000001ff734834100000018f4aa0c010000001a190f90010000001578e226010000001651bfba0100000011fd1a400100000011af23c10100000011fd1a400100000011af23c1010000000b058a74010000000a6e7a94010000001328cb71010000000b9c9a54010000000b9c9a54010000000539abd9010000001e7b151c810000001862774a0100000014773667410000000fad038b010000000fad038b0100000008b573bf010000000fad038b0100000008b573bf0100000008b573bf01000000037bc7e60100000014773667410000000fad038b010000000c313ba50100000008b573bf0100000008b573bf01000000037bc7e60100000008b573bf01000000037bc7e601000000037bc7e601000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,5,7,3,71],⟨[0,1],[]⟩⟩,[(8018,.height 3),(33333,.height 7),(5326,.successor 1),(7541,.gap 3 6),(15559,.gap 4 6),(12448,.nested 5 6),(17774,.successor 6)],0x100000021945550e10000001fe333f7e100000018e87ed0010000001a094beb01000000156e33c6010000001642d4258100000011f3e8bc0100000011a3bd0d8100000011f3e8bc0100000011a3bd0d810000000aff52a8010000000a66f9310100000013209cb7010000000b97a4cc010000000b97a4cc010000000537708f010000001ef3bd8a01000000185826e88100000014dddf88010000000fa667a6010000000fa667a60100000008b1cde8810000000fa651ad0100000008b1bb990100000008b1bb9901000000037a4b0a010000000fa667a60100000008b1cde88100000008b1cde881000000037a59b00100000008b1bb9901000000037a4b0a01000000037a4b0a01000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,5,7,3,75],⟨[0,1],[]⟩⟩,[(1357,.height 4),(40570,.height 7),(1492,.successor 1),(20352,.gap 4 6),(17368,.nested 5 6),(18860,.successor 6)],0x100000025bc75648100000023cf6b21810000001cf2cb16010000001cb2bfd2810000001e90d99f0100000021624a578100000019b69f5e010000001a459f0881000000133e5694010000001313a6d80100000010022adc010000000fd77b20010000001368f7aa01000000102cc49f0100000009b48328010000000747625e0100000021f7b169810000001ab0565e810000001c82230f2100000015d6112101000000102cda98010000000c21a3f201000000102cc49f010000000c2191a2810000000747625e0100000004da41940100000010fbcbe3810000000c2191a28100000004da41940100000004da32ee01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,5,7,3,79],⟨[0,1],[]⟩⟩,[(1113,.height 4),(40600,.height 7),(1471,.wait 1 2 1),(20548,.gap 4 6),(17329,.nested 5 6),(18938,.successor 6)],0x100000025e15ae36100000023fbca14210000001d0cc30dc10000001d0cc664610000001e55be442100000021900c83a100000019d27676010000001aa108d3e1000000135ddbbd81000000135dddde0100000010238f25c10000001023914641000000135dda348100000010238bc80100000009aef29881000000074335080100000021903875a10000001aa12d72e10000001cb8af990100000015c9a496410000001023a25d410000000c1ab8666100000010239cdf010000000c1ab3d281000000074343ae0100000004d78274010000000c1aa616e100000004d777778100000004d773ce01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,3,87],⟨[0,1],[]⟩⟩,[(39900,.height 7),(1300,.vote 5 6),(2100,.successor 1),(21000,.gap 3 6),(16800,.nested 5 6),(18900,.successor 6)],0x1000000233438e801000000218fa6e4010000001bedb244010000001b9392fa0100000015f19e5a0100000016c3e75c01000000128a6fe401000000124e5b08010000001916ff1c01000000193ac262010000000fb3bcbc010000000f77a7e00100000012c684c00100000009634260010000000fa56ea001000000070a71c801000000201322c80100000019d0f6880100000014570fd0010000000fa56ea001000000151f5558010000000bbc12f8010000000fa56ea001000000070a71c8010000000bbc12f80100000004b1a130010000000bbc12f80100000004b1a1300100000004b1a13001000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,1,5,7,3,95],⟨[0,1],[]⟩⟩,[(37126,.height 7),(19094,.vote 4 6),(11958,.vote 5 6),(21215,.nested 5 6),(10607,.successor 6)],0x10000002473fb1f21000000221501fd610000001e6d4d47810000001c279d3b21000000205cfbb0410000001f1e4eb1e10000001b7699fc010000001930e9efa10000001a148c2ac100000017b5930901000000171dd8df4100000014bedfbd8100000011c8251f010000000ed1757d010000000bdac9848100000008e41639010000001da32013c100000017b5b3fe8100000019af7fa30100000013c2138dc100000013c2138dc10000000ed18e35210000000bdadbd40100000008e424df0100000008e424df0100000005ed6dea0100000005ed6a4081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,3,103],⟨[0,1],[]⟩⟩,[(33561,.height 7),(465,.vote 5 6),(15632,.both 1 2),(16781,.gap 3 6),(16781,.gap 4 6),(16781,.successor 6)],0x1000000179bf32481000000179bfa1d81000000187520958100000016950df38100000011782f21810000000f981c7f8100000010f4b966810000000f14a66a8100000010f4b966810000000f14a66a81000000097459e481000000079446348100000014a104eb010000000c809de9010000000c809de90100000005a03d2c010000001507f19c0100000014a104eb010000000d0413fe010000000c809de9010000000c809de90100000005a03d2c0100000010e0e376010000000960784381000000096078438100000003c028c80100000009608a930100000003c0376e0100000003c0376e01000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,1,5,7,3,111],⟨[0,1],[]⟩⟩,[(33848,.height 7),(3326,.vote 4 6),(18468,.vote 5 6),(10510,.both 1 2),(22565,.gap 4 6),(11283,.successor 6)],0x10000001c16144a610000001ad348aec10000001bbda3c36100000017f542bf010000001c160c4ea1000000184dae06410000001938091ae1000000156fa8168100000011a741b6410000000f21aaef810000000f21a70dc10000000c9c104701000000142cd8ed81000000118e506f010000000a166e4b810000000790d3a301000000170ab694c1000000142cb7f80100000013aded40c100000010cfeea4010000000a165bfc010000000790c4fd0100000010cfeea4010000000c9bf2fb010000000790c4fd01000000050b2dfe01000000050b2dfe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,3,119],⟨[0,1],[]⟩⟩,[(34996,.height 7),(15802,.vote 5 6),(6584,.successor 1),(20790,.gap 3 6),(7622,.nested 5 6),(14206,.successor 6)],0x10000001c239436010000001ac3a8a88100000019e3166c8100000016e532eb410000001314c651c100000011404a11810000001097dc64810000000e9944b901000000179047ea8100000014926469410000000e450de2810000000c467637010000001296741001000000094b3a08010000000f7d60b80100000006f86b86010000001ac478c9c1000000163ad57c310000000f5813c4c10000000bf4afc44100000011f968348100000009199683010000000f7d60b80100000006f86b86010000000b9e088a0100000004a59d040100000004a59d0401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,3,127],⟨[0,1],[]⟩⟩,[(29398,.height 7),(10118,.vote 4 6),(60484,.vote 5 6)],0x10000001d91c072010000001a48ab10010000001a48ab100100000016ff95ae010000001a48ab100100000016ff95ae0100000016ff95ae0100000013b6804c0100000016ff95ae0100000013b6804c0100000013b6804c01000000106d6aea01000000121fa295010000000ed68d33010000000d2455880100000009db40260100000013b6804c01000000106d6aea01000000106d6aea010000000d245588010000000d2455880100000009db4026010000000d2455880100000009db40260100000009db40260100000006922ac401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,5],⟨[0,1],[]⟩⟩,[(9266,.height 6),(32718,.vote 1 2),(5838,.vote 3 4),(21233,.vote 4 5),(23706,.vote 5 6),(177,.both 1 2),(1384,.both 3 4),(2578,.both 4 5),(3099,.nested 5 6)],0x100000008e5315db100000007e46fe00100000008519585410000000776939c71000000079a4baea100000005d5cb8f6100000005fc95716100000005219763c1000000051b40e2810000000415c8c6c100000003f1b483010000000316be2bc100000002f7d37761000000020ad8d681000000020ae7fc010000000160e0ea01000000022885cbc100000001fdf07cc10000000129823e6100000000fef4a5c1000000011b5cedd100000000d47fd8f1000000007f823a010000000054fc57c100000000fefb75810000000054fbf6410000000055038901000000000000000,0x2060002e5200134a600b000ba8002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,5,7,7,2],⟨[0,1],[]⟩⟩,[(9714,.height 7),(28916,.vote 1 2),(14549,.vote 4 5),(13813,.vote 5 6),(12784,.vote 6 7),(2608,.both 3 4),(4860,.both 4 5),(5842,.nested 5 6),(6914,.nested 6 7)],0x10000000a3cb282c100000008facf1a410000000717f7c1a10000000822ecdea10000000891eeef0100000006fb532301000000059cc6fc41000000064246e181000000058adf47810000000551e019a100000003e6c2b0c100000003c158268100000004b1b90cc100000003212fb921000000032119914100000001e0ae330100000004b1a151c100000003211bf2a100000002d0ed15c1000000019085c0a100000002d107304100000001909b8161000000019085598100000000a037a00100000006cb8092c100000005d9b8fa410000000551f28ea1000000042a58d30100000003c168618100000003211d69a100000001e0b1468100000002d1122cc10000000190a4a92100000001908e814100000000a03ef3010000000321163c2100000001e0ab88810000000190800a2100000000a0336081000000019095cae100000000a044c78100000000a0330e01000000000000000,0x41c8480000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,7,3],⟨[0,1],[]⟩⟩,[(9759,.height 7),(25883,.vote 1 2),(15163,.vote 4 5),(13999,.vote 5 6),(11370,.vote 6 7),(3506,.both 1 2),(2621,.both 3 4),(4882,.both 4 5),(5869,.nested 5 6),(6946,.nested 6 7)],0x100000008a0f357c1000000082c9ddb71000000093ad79361000000082c9d40c100000007ff9d8e910000000649af781100000007522656c10000000649ad04e1000000068cd715d100000005584af7d100000004c2cb6b2100000003c5d41ac100000004b742e6c10000000324cdbbb10000000324e3362100000001e2e97d0100000004b73b4c810000000324c765d100000002d46313d10000000192688bf100000002d455c04100000001925d70f1000000019272eb6100000000a0f60e0100000004b7548e7100000005584a01c100000003755c391100000003c5d4cce10000000324edc6d100000001e2f1f0c100000002d460bcc100000001926698b100000001927c132100000000a0fd61010000000324d32e4100000001e2dca9e1000000019274545100000000a0f72ec1000000019269396100000000a0ee4c6100000000a0ff7b21000000000000000,0x1c95000000000000000000000112800000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,7,5],⟨[0,1],[]⟩⟩,[(3909,.height 3),(11697,.height 7),(27832,.vote 1 2),(13875,.vote 4 5),(10321,.vote 5 6),(6704,.vote 6 7),(8406,.both 1 2),(3641,.both 4 5),(5826,.nested 5 6),(7788,.nested 6 7)],0x10000000a58b85761000000099c672b410000000f8da608010000000b5bc2ba510000000ac113990100000007dd1003810000000c4e48cd8100000008bcbd15e10000000aeea09621000000076d3e6301000000082f43a991000000053e0e1da1000000068d8712f1000000045e58a241000000045e5fb601000000029f063a01000000068d8c0fd1000000045e5cca5100000003ee8bd571000000022f31ef0100000003ee80d8f1000000022f28c741000000022f2fdb0100000000dfacbe010000000b2f465201000000076d396351000000085fbf7681000000053e0a1de1000000076fed9e21000000045e61ca010000000520671091000000029f07e3a100000003ee80d8f1000000022f28c741000000022f2fdb0100000000dfacbe01000000045e5cca51000000029f03e3e1000000022f31ef0100000000dfae67a1000000022f28c74100000000dfa714a100000000dfacbe01000000000000000,0x1050000400184a0000000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,7,7],⟨[0,1],[]⟩⟩,[(10495,.height 7),(27225,.vote 1 2),(15288,.vote 4 5),(13176,.vote 5 6),(6946,.vote 6 7),(5021,.both 1 2),(2818,.both 3 4),(5250,.both 4 5),(6312,.nested 5 6),(7470,.nested 6 7)],0x100000007fc4c28f100000007702b5b210000000aaa6f58b100000008ca6db2d100000007f77dbf010000000615f9dec100000008618a1d5100000006c31ad0010000000764db513100000005bf6c88a1000000056b860541000000040ea89b4100000005123e122100000003617ebc61000000036181065100000002074de50100000005125989610000000361959fc1000000030affc8c100000001b0cad491000000030aec83a100000001b0bac5a100000001b0bd0f9100000000ad17860100000005bf83d7d1000000040ebcb80100000003619a33a10000000207620941000000030af7802100000001b0c3ed6100000001b0c6375100000000ad1ed901000000036197e0510000000207602d0100000001b0cd152100000000ad24574100000001b0bd063100000000ad177e8100000000ad195341000000000000000,0xd64000001200000018d1840000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,5,7,7,9],⟨[0,1],[]⟩⟩,[(1601,.height 6),(7109,.height 7),(27274,.vote 1 2),(7310,.vote 3 4),(18637,.vote 4 5),(16761,.vote 5 6),(10515,.vote 6 7),(2413,.both 4 5),(3861,.nested 5 6),(4518,.both 6 7)],0x100000009a11cfc5100000008a7eb0a510000000851f8bb110000000845361dc100000008ef2b2f8100000006e9c6f1c100000006556edbf1000000061658aea1000000045704a2d100000003cd0ce6010000000445e4a31100000003b26cb961000000040513c6610000000314ae9bf1000000021059f3a100000001e2b96d410000000461441be100000002fcf0b2a100000001fad3e771000000018a5e77f1000000025a70fab1000000018a59e41100000000e7e353e100000000a74273c100000005573db2e100000003f91be8e10000000364c3d31100000003794edfa100000001fc7c0df100000001bca55e210000000172887a9100000000943485c100000001bcb14e6100000000943c52a1000000009438a921000000000000000,0xecc336400200000000092a400000000064326982000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,7,11],⟨[0,1],[]⟩⟩,[(7303,.height 7),(26562,.vote 1 2),(6897,.vote 3 4),(17922,.vote 4 5),(20317,.vote 5 6),(10924,.vote 6 7),(1979,.both 4 5),(3167,.nested 5 6),(4930,.both 6 7)],0x100000008576cea3100000007867c253100000006ff91a4f10000000740042231000000079f889f4100000005fda7154100000005555d6511000000054baff96100000003c595a5b1000000035271c78100000003ab2925310000000342633ea1000000037ad2449100000002b744108100000001d770f3e100000001b2a67bc100000003af9157a1000000028b9d315100000001bd2b1511000000015ba78a010000000205f30051000000015b99ce6100000000d60b14a1000000009c84ad41000000033d5209a100000002d99d4461000000016cd536e1000000012ff85f6100000000799d2141000000016cc5e0a100000000799af46100000000798ff7e1000000000000000,0x40698ccd988000058000000000000c4634c0000000000081a61d4d3040014000000284000000000912400000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,7,13],⟨[0,1],[]⟩⟩,[(3431,.height 6),(5948,.height 7),(31152,.vote 1 2),(7040,.vote 3 4),(16400,.vote 4 5),(16893,.vote 5 6),(9271,.vote 6 7),(2566,.both 4 5),(4105,.nested 5 6),(3193,.both 6 7)],0x10000000a19560451000000090d002b5100000008b95be09100000008959bfa01000000094d2edc810000000734832a8100000006aafae821000000065dc248a100000004a09f9ee100000004072c70d1000000047a16b9c100000003d9eca861000000043c1287010000000335a94a81000000022e6330f100000001f3b5a1e100000004a4beb5110000000324ce101100000002165416a1000000019acf4b51000000027d3a0eb1000000019add06f100000000f32d8e5100000000ab1238a100000003a928e95100000003b1796621000000022356f39100000001d8b5fe810000000189fbbcf1000000009d9130a100000001d8c5d441000000009d939d41000000009d9e99c1000000000000000,0x1d9880000000048920000000034c3274c2000000800000120000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,7,15],⟨[0,1],[]⟩⟩,[(7872,.height 7),(27557,.vote 1 2),(6799,.vote 3 4),(18207,.vote 4 5),(19242,.vote 5 6),(9078,.vote 6 7),(2209,.both 4 5),(3534,.nested 5 6),(5501,.both 6 7)],0x100000008da100a8100000007f8d7ca810000000777e0271100000007a92975b10000000813417d810000000650d0fd8100000005ac254f7100000005a94cbcc100000003f5fac691000000037d73327100000003e06a77d10000000373743e4100000003b68dcd9100000002e03c89c100000001e66e26b100000001c54c7d6100000004051d54d100000002c346288100000001d3a4e9b10000000170157631000000022a4c5fa100000001701e9df100000000d7128591000000009ece2721000000032e142041000000019709c8e100000001533927f10000000087b02f2100000001970392e10000000087a96aa10000000087b0bda1000000000000000,0x34c668c00a0000000486120000000001a61a9a608000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,5,7,7,21],⟨[0,1],[]⟩⟩,[(4908,.height 6),(4958,.height 7),(31499,.vote 1 2),(5137,.vote 3 4),(17917,.vote 4 5),(20410,.vote 5 6),(10328,.vote 6 7),(2540,.both 3 4),(122,.successor 4),(2181,.nested 5 6)],0x10000000af39b1ec100000009deadbc810000000a186125c100000009565fd7010000000942a7fd01000000079f75890100000007c77f1ec100000006e64ac081000000080a9f594100000006d4a37d4100000006196911c100000005123b698100000003967e56a1000000025e71b5010000000439dfa7e100000002c579fa0100000004806ab9c100000002ac5fed4100000003731b5781000000021ce4eee1000000025e6d2a81000000012661ab81000000021cecfd610000000114b7d80100000003b7bff941000000030c2009410000000250e59dc100000001d413e1810000000186140be1000000009c0a4a010000000186065041000000009bff4d81000000009c05bf81000000000000000,0xc20002400000840000000018400809000800000004000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,7,23],⟨[0,1],[]⟩⟩,[(4435,.height 6),(4107,.height 7),(29991,.vote 1 2),(4744,.vote 3 4),(21863,.vote 4 5),(20199,.vote 5 6),(9911,.vote 6 7),(2295,.both 3 4),(483,.successor 4),(1971,.nested 5 6)],0x1000000092ffa8e2100000008406a8bd1000000088fff356100000007efea5fa100000007b3717271000000064dfca87100000006784730a100000005bc005661000000069976ca110000000596b323d100000004ed88454100000004150f66810000000328924721000000020e9eeac10000000366df67b1000000022bb9a00100000003fc0592e100000002551949a100000002ddf9afd100000001b36e0821000000020e9a442100000000f4a8116100000001b36ccbb100000000cf5df00100000002c0ea5bd100000001a6f596810000000160748fb1000000008cfdc00100000001606ffbd1000000008cfa1681000000008cf91961000000000000000,0x30400220000002080000000188c8041240040000000000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,7,29],⟨[0,1],[]⟩⟩,[(5141,.height 6),(2856,.height 7),(27428,.vote 1 2),(11374,.vote 3 4),(22170,.vote 4 5),(20328,.vote 5 6),(8418,.vote 6 7),(2285,.nested 5 6)],0x10000000941a9e941000000085cde2241000000083c2e36c100000007a91a3c81000000085cde22410000000693469441000000067296a8c100000005bed2c30100000004fab512c1000000042641418100000004a8ff1ac100000003d48b498100000002b68abc01000000023bf9c801000000023bf9c80100000001ea43d00100000003d4947141000000028db8e7c10000000220c29e410000000198926be100000001988dd80100000000f521e80100000000f521e80100000000a36bf001000000026d0552c100000001ea47798100000000a36bf00100000000a36f9981000000000000000,0x6840033000000208000000010300212000000000000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,7,31],⟨[0,1],[]⟩⟩,[(4935,.height 6),(2741,.height 7),(27407,.vote 1 2),(10930,.vote 3 4),(22370,.vote 4 5),(20559,.vote 5 6),(8865,.vote 6 7),(2193,.nested 5 6)],0x100000008e288e2410000000806ec2e4100000007e78d2cc1000000075a5dfc810000000806ec2e41000000064fb2c641000000063053c4c10000000583c5930100000004c7860bc100000003fb98d88100000004791a5cc100000003ad2d2981000000029aa59f010000000225006f010000000225006f0100000001d694c00100000003ad1905410000000273669fc1000000020ad3624100000001881efee100000001881a6b0100000000eb430d0100000000eb430d01000000009cd75e0100000001d6a70f81000000009ce60401000000009cdb0781000000000000000,0x1818003300000008300000000040c80412000000000000001000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,7,39],⟨[0,1],[]⟩⟩,[(4821,.height 6),(8697,.height 7),(41489,.vote 1 2),(18336,.vote 4 5),(5385,.vote 5 6),(4540,.both 1 2),(4491,.both 3 4),(8367,.both 4 5),(3876,.successor 5)],0x100000009f8cf10f1000000090aefe3a10000000b69711f210000000a1ed5bb21000000090df26b4100000006e33ae64100000008acd61281000000076d2dc611000000083d2e6c8100000006b5475a41000000055b5afcc1000000043198df71000000078b08b43100000004d95fe96100000004d96078d100000002b1a64b0100000005ed3c7c1100000003c5829601000000039789e641000000019dc9cd6100000004d961db3100000002b1a7725100000002b1a7e9d10000000113dc1e0100000004d961db3100000002b1a7725100000002b1a7e9d10000000113dc1e0100000002b1a911210000000113dd0a410000000113dd69e1000000000000000,0x60500002000000606b4000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,7,47],⟨[0,1],[]⟩⟩,[(5349,.height 6),(7657,.height 7),(31917,.vote 1 2),(8289,.vote 3 4),(24528,.vote 4 5),(7312,.vote 5 6),(7657,.both 1 2),(4983,.both 4 5),(2308,.successor 5)],0x100000009c0d348b10000000937e408010000000e9b4823910000000b40bb5fa10000000b0e3b1aa100000007e59d8d610000000b69a78d31000000085e6f2821000000087ebad81100000005d9d5857100000007379d795100000004c83efd610000000792802021000000056158b81100000003fc3da40100000002fd2e3b0100000006787167a1000000042f2e6f2100000002641742b100000001cb10c26100000004c853247100000002fd32d13100000001cb1bbd010000000132127e0100000002fd32d1310000000132127e010000000132162961000000000000000,0xc8084000000000000006409a486000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,5,7,7,55],⟨[0,1],[]⟩⟩,[(4759,.height 6),(6531,.height 7),(42613,.vote 1 2),(2950,.vote 3 4),(25197,.vote 4 5),(7919,.vote 5 6),(4433,.both 3 4),(3826,.both 4 5),(1772,.successor 5)],0x10000000aac348b2100000009728487f1000000092fa0d74100000009450d89c10000000862372c5100000006d9dad65100000006871a5f810000000661c8e761000000079767324100000006bc93789100000004dc01e6a1000000044134194100000005d9b5ab31000000038bb5abb100000004c963c77100000002a8c7c90100000004c943742100000002a8b13461000000038ba3ba9100000001986c504100000003b916366100000001987867e100000002a8c4970100000001104fea0100000002a8c4970100000001104fea0100000001104d5ba1000000000000000,0x8000000000000000100000000000000000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,7,63],⟨[0,1],[]⟩⟩,[(5356,.height 6),(5356,.height 7),(39776,.vote 1 2),(7676,.vote 3 4),(33544,.vote 4 5),(8291,.vote 5 6)],0x10000000b8f16db010000000a5c9dd3010000000a5c9dd30100000009109ab5010000000ac641480100000008614f380100000008614f3801000000072ed63001000000072ed6300100000005fb0efd2100000005fc5d280100000004c9e42001000000051682620100000003fd93700100000003fd93700100000002fe2e94010000000430a79c0100000002fe2e94010000000264f2100100000001cbb58c0100000002fe2e940100000001cbb58c0100000001cbb58c0100000001327908010000000132790801000000000000000,0x80000000000000000000000a1000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,7,71],⟨[0,1],[]⟩⟩,[(1593,.height 3),(29428,.height 7),(12179,.vote 5 6),(6297,.both 1 2),(11000,.gap 3 6),(12593,.gap 4 6),(10075,.nested 5 6),(16834,.successor 6)],0x1000000166a6db25100000013b44f93a1000000151cba16d10000001684e1efc100000010fe50d5710000000e131be1010000000f7b8524810000000f7b666ea10000000f7b8524810000000f7b666ea100000009da42cbe100000009da34d0810000000f7b58b3010000000962076f010000000962076f010000000438f3a20100000013b43746610000000caabf6ec10000000caabf6ec10000000709917a210000000caaaef401000000070983be81000000070983be8100000002d0a26c010000000caaa975c100000007097f2aa100000007097f2aa100000002d09ec2810000000709716f0100000002d093c60100000002d093c601000000000000000,0x2000000,4⟩,
  ⟨⟨[0,0,1,1,5,7,7,79],⟨[0,1],[]⟩⟩,[(27554,.height 7),(19752,.vote 5 6),(2689,.wait 1 2 1),(14707,.both 4 5),(23532,.nested 5 6),(11766,.successor 6)],0x100000018378131d100000015701c7ed1000000152c6e6ad1000000152c7232b100000016186a814100000013ac69bad10000001368bba6d10000001368bf6eb10000000e1da088310000000e1da440e10000000c59edc4310000000c59f17ce10000000e1d959ae10000000bc351a851000000070ecb1001000000054b184c010000001368bf6eb10000000fe15d4da10000000bc367a15100000008d28f7d110000000bc351a85100000008d27d2d91000000054b184c01000000038765880100000008d28ed6b1000000038773a8e100000003876502e1000000000000000,0x8800000,4⟩,
  ⟨⟨[0,0,1,1,5,7,7,87],⟨[0,1],[]⟩⟩,[(27885,.height 7),(9089,.vote 4 5),(26775,.vote 5 6),(13943,.gap 3 6),(11154,.nested 5 6),(11154,.successor 6)],0x1000000186dc62fc1000000154ffa58c100000013c9ed71010000001617784b010000000fe4a57c810000000f1462aac10000000e4fe21a010000000f14665441000000117396648100000011739f8c410000000b37feb6810000000b380260010000000ceed1948100000006b339e6810000000acdb4050100000004fc7205010000001406a543c10000000c8be26e810000000ef57704810000000891f08f410000000b87e39801000000059c0883010000000891f9b70100000003bd5b020100000007ca86c141000000031dcbd701000000031dd32a01000000000000000,0x11000000000000,4⟩,
  ⟨⟨[0,0,1,1,5,7,7,95],⟨[0,1],[]⟩⟩,[(24182,.height 7),(18473,.vote 4 5),(36617,.vote 5 6),(13818,.nested 5 6),(6909,.successor 6)],0x100000019aeb1f2c100000016fad7b0c100000015e21ca001000000156f7df9410000001718127a81000000150ca875c100000013f3ed650100000013814ebe4100000010fccc3c810000000f717285010000000f0e9d01810000000d83434a0100000009a6ec270100000007b8bcec0100000007b8bcec0100000005ca8db101000000123f8da9e10000000eef0982810000000cde85378100000009a6e2ff4100000007b8bcec0100000005ca8db10100000005ca8db10100000003dc5e760100000003dc572301000000000000000,0x48200000000,4⟩,
  ⟨⟨[0,0,1,1,5,7,7,103],⟨[0,1],[]⟩⟩,[(25028,.height 7),(14974,.vote 5 6),(11657,.both 1 2),(10800,.successor 2),(12514,.gap 3 6),(12514,.gap 4 6),(12514,.successor 6)],0x100000010776270f10000001046573041000000108fe436910000000f29e4a6010000000ed01e05a10000000aae3d2da10000000ac44ba311000000097942b3010000000dfc4291410000000be33dd3010000000864288ea100000006fe245e010000000f625002010000000952db28010000000952db2801000000043215d2010000000f625002010000000952db28010000000952db2801000000043215d2010000000c9641760100000006fe245e0100000006fe245e0100000002cc0e8c0100000006fe245e0100000002cc0e8c0100000002cc0e8c01000000000000000,0x2080000,4⟩,
  ⟨⟨[0,0,1,1,5,7,7,111],⟨[0,1],[]⟩⟩,[(24870,.height 7),(8999,.vote 4 5),(26328,.vote 5 6),(7658,.wait 1 2 1),(16034,.both 4 5),(11884,.nested 5 6),(4227,.successor 6)],0x1000000158b2122d1000000139eb0aed1000000158b25d201000000139eb7fe11000000157df6ee0100000011b23abd81000000139eb0ece100000011b2420cc10000000dd95801410000000bece78f910000000bece31c210000000a00719e410000000ff6e9fc410000000d55eb99e10000000845123701000000062789670100000011b072ca110000000f61dac6c1000000093a5e379100000006ebc634410000000e3ae5c3e10000000a93a2e39100000006ebcd8b01000000049d33b20100000003d8e83741000000000000000,0x10000000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,5,7,7,119],⟨[0,1],[]⟩⟩,[(25769,.height 7),(21528,.vote 4 5),(39818,.vote 5 6),(12884,.gap 3 6)],0x100000015997fc20100000012b83df70100000011ffef5901000000108f4aca010000000e666643010000000cf5c1b4010000000cf5c1b4010000000b851d25010000000fd6f4d9010000000dae01ac010000000a1478960100000008a3d407010000000dae01ac0100000007eb7e16010000000b8504bb0100000005c28ae90100000014e113d8010000000e6648f7010000000ee11e470100000008a3c561010000000ee11e470100000008a3c561010000000accad918100000005c283960100000002e13a7801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,7,127],⟨[0,1],[]⟩⟩,[(20315,.height 7),(28718,.vote 4 5),(50967,.vote 5 6)],0x100000016b42b0a01000000146ef38901000000146ef389010000001229bc0801000000146ef389010000001229bc08010000001229bc08010000000fe48487010000000fe48487010000000d9f4d06010000000d9f4d06010000000b5a1585010000000b5a1585010000000914de04010000000914de040100000006cfa683010000000d9f4d06010000000b5a1585010000000914de040100000006cfa683010000000914de040100000006cfa6830100000006cfa68301000000048a6f0201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,9,2],⟨[0,1],[]⟩⟩,[(2164,.height 4),(2164,.height 5),(5723,.height 7),(29089,.vote 1 2),(15634,.vote 4 5),(16787,.vote 5 6),(26275,.vote 6 7),(77,.successor 3),(2087,.both 6 7)],0x1000000093c7c1c41000000081abcdb9100000007cb4544d100000006f495ace100000009b3ccca6100000007704e49010000000720d6b241000000064a2b89a10000000587bde4d100000004a8474f8100000004dd5830e100000003fde60ae10000000427384661000000035398bb2100000002d7cc2a21000000022d73c421000000049f3e9ab1000000039bbbf41100000003b07ef64100000002df61f4b1000000024b5ee20100000001a9d1e8b100000001a9d1e8b100000000d8d4b5610000000493ea36b100000003de9550b10000000324d87cb100000003a09118d100000002e6d8b42100000001b15ed4b1000000017367eac1000000019cba2641000000013584f5b100000000b9b864b1000000007bca596100000001ef4ce001000000017379a801000000007bd33801000000007bd33801000000000000000,0x1200120000000000000000002400000000000000900241000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,3],⟨[0,1],[]⟩⟩,[(2200,.height 4),(2200,.height 5),(5941,.height 7),(29338,.vote 1 2),(15927,.vote 4 5),(17181,.vote 5 6),(25013,.vote 6 7),(78,.successor 3),(2122,.both 6 7)],0x100000009817da8410000000860538961000000080f88e8e10000000731c62a410000000a03d4dd4100000007afa74701000000075edca68100000006811a25c100000005bb5ad6e100000004d4ab6c01000000050aaf10410000000423ffe341000000044df6b84100000003735570f100000002f5733dc10000000244c830c100000004bd71d92100000003b59e4d6100000003cd0fae8100000002f4616dd100000002616928b100000001b9ab05d100000001b9ab05d100000000e3730e4100000003ef1442210000000332406a2100000003b02186e100000002f34decc100000001b898ba210000000179a6b88100000001a39d8d81000000013ab5cd5100000000bcd39a21000000007de2144100000001f78a40010000000179a7b001000000007de29001000000007de29001000000000000000,0x480120000000000000000012000000000002012012080000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,5,7,9,5],⟨[0,1],[]⟩⟩,[(3899,.height 4),(3899,.height 5),(7384,.height 7),(43220,.vote 1 2),(13643,.vote 4 5),(9951,.vote 5 6),(14104,.vote 6 7),(138,.successor 3),(3761,.both 6 7)],0x10000000cf31081510000000b44a6f5510000000ae4eb25f100000009964096210000000dd240fd010000000a659c93610000000a05e0c40100000008b733076100000007687bc4510000000619d1348100000006896b08c1000000053abd4c21000000058512eaa1000000045b9b1a11000000037c7c14e1000000029d61d2e10000000827e84631000000059a64783100000004cb185b01000000045b8b3a0100000002e7b66271000000022dc99501000000022dc9950100000000df209ba10000000689481bd100000005aa2dd9d10000000619ce07b1000000053ab098e100000003ebf955d1000000030cdf13d1000000037c78e811000000029d5b794100000002e7b117c1000000022dc99501000000014eaa8fd100000000df209ba1000000030cdbe701000000029d4ec601000000014ea7630100000000df1a420100000000df1a4201000000000000000,0x20000001800100000081200410001000300002,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,7],⟨[0,1],[]⟩⟩,[(2335,.height 4),(2335,.height 5),(6635,.height 7),(32743,.vote 1 2),(14911,.vote 4 5),(14706,.vote 5 6),(24000,.vote 6 7),(83,.successor 3),(2252,.both 6 7)],0x10000000a79ccc1c10000000938bc5fc100000008ec75af4100000007f7a87d810000000aff505a010000000873b6f28100000008277042010000000732a690810000000660d5474100000005628f7201000000059bd6da81000000049d94858100000004ca27398100000003d8a95a210000000353128081000000028e1e9481000000063ea971a10000000438a523a1000000042b5a6701000000033a5f4e6100000002a7d0d5a100000001ec590d6100000001ec590d61000000010444bd8100000003647328c10000000321939a8100000001d39edac10000000190c64d0100000001bd590101000000014dfd806100000000c866a6c100000000859519810000000190d44e0100000000859c1a0100000000859c1a01000000000000000,0x100240000000000600000000001889040400002000000080000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,9],⟨[0,1],[]⟩⟩,[(4486,.height 4),(11172,.height 7),(31997,.vote 1 2),(29184,.vote 2 3),(6447,.vote 4 5),(4492,.vote 6 7),(1357,.both 1 2),(4179,.both 5 6),(6686,.nested 6 7)],0x10000000c6caeb1910000000ad6618e210000000afe3f84110000000958080d910000000b38decb3100000009678f43f1000000098adace1100000008058723b1000000079b78332100000005d598ec9100000006a6707d61000000050371077100000005d5957c4100000005036e29d1000000039183c9f100000003020da3e100000007ce238d8100000005f14ce041000000062846c34100000005037a2f3100000003a4655d910000000281bd17910000000281ba3a010000000100b0e40100000007ce1d436100000005f14554110000000628407911000000050373e50100000003a45dd1610000000281b6cd710000000281b3efd10000000100abdbe100000005a47fcbb100000003a945077100000004060009b100000003021741c100000001c2d45e910000000100b32ee10000000100b0e401000000000000000,0xa3800010014c244000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,11],⟨[0,1],[]⟩⟩,[(2833,.height 4),(2833,.height 5),(6618,.height 7),(30775,.vote 1 2),(37904,.vote 2 3),(6306,.vote 4 5),(10091,.vote 6 7),(2639,.both 6 7)],0x10000000a4c9497f100000008ed21e3f100000007cd6ba3010000000719537781000000087eeb88a10000000733395841000000069063aeb100000005e3b1b77100000005e0e2280100000004cec9c7f100000004da56b12100000003ea358ae100000004cec9c7f100000003ea358ae10000000331e7c8c1000000027fa9692100000005c9cf04310000000475adc591000000048249b841000000038a5ea2f100000002b27300c100000001f51b13f100000001f51b13f100000000eec770610000000402aa6991000000032a8680f1000000019542f1f1000000019542f1f100000000a21a886100000002886c180100000001e651120100000000a21b060100000000a21b0601000000000000000,0xc01080000021000030a344300000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,5,7,9,13],⟨[0,1],[]⟩⟩,[(2991,.height 4),(2991,.height 5),(6335,.height 7),(39692,.vote 1 2),(32367,.vote 2 3),(4419,.vote 4 5),(8420,.vote 6 7),(2786,.both 6 7)],0x10000000a2512032100000008c4ad9c21000000079ef580c100000007056cebf100000008a11584810000000713198b51000000066ab70f5100000005d12e7a8100000005a821982100000004a380672100000004a907816100000003c4d4b2b100000004a380672100000003c4d4b2b100000003023f3b810000000258b7e1c100000006ba7bbc7100000004991d7a7100000003e3dce011000000038e4a2311000000027bf506e100000001e26c721100000001e26c721100000000d6cae14100000003ad49ed910000000357b73091000000023a77e3e100000001abd97f9100000001abd97f9100000000ab221f410000000257032b010000000201706e010000000100b8370100000000ab257a0100000000ab257a01000000000000000,0x20084002981185101100828c1110002,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,15],⟨[0,1],[]⟩⟩,[(2061,.height 4),(2061,.height 5),(2061,.height 6),(4902,.height 7),(28473,.vote 1 2),(45565,.vote 2 3),(3371,.vote 4 5),(11507,.vote 6 7)],0x100000009c72a8c01000000088a059501000000075f33c7810000000697fd3e8100000007b4fd730100000006955417810000000635b68d81000000056e80048100000005bfc81f8100000004d296b00100000004bd9a5f8100000003e410ad0100000004d296b00100000003e410ad01000000036e223f0100000002a6ebb601000000061f65a981000000041b0a29810000000414ee71010000000318dc698100000002b93edf8100000001f208568100000001f208568100000001187ea401000000024da826010000000126d413010000000126d413010000000075ee6e010000000161cb4a010000000075ee6e010000000075ee6e01000000000000000,0xe00000800001000000e011840000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,21],⟨[0,1],[]⟩⟩,[(1711,.height 5),(1711,.height 6),(3960,.height 7),(25983,.vote 1 2),(7492,.vote 3 4),(22375,.vote 4 5),(22062,.vote 5 6),(14706,.vote 6 7)],0x100000008c0b22a0100000007ed7ec80100000007ed7ec801000000071a4b660100000007ed7ec801000000064718040100000006471804010000000573e4a2010000000542f0e501000000046fbd830100000004a0b1400100000003cd7dde01000000033aa2a701000000029863020100000002c956bf010000000227171a01000000042f65580100000002eae60e0100000002799a26010000000248a6690100000001d75a810100000001959f1c810000000153e3b80100000000e297d00100000001b891a5010000000156aa2b0100000001879de8010000000125b66e010000000092db37010000000061e77a010000000092db37010000000061e77a01000000000000000,0x48840000000000000000243048000000000864306410000000000908000000084842000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,23],⟨[0,1],[]⟩⟩,[(1132,.height 5),(1132,.height 6),(4190,.height 7),(25229,.vote 1 2),(7465,.vote 3 4),(21384,.vote 4 5),(23007,.vote 5 6),(16461,.vote 6 7)],0x100000007e57c0001000000072cd57e01000000072cd57e0100000006742efc01000000072cd57e0100000005bb887a0100000005bb887a010000000502e1f80100000004e27ef4010000000429d87201000000044a3b7601000000039194f40100000003306be8010000000298286a0100000002b88b6e01000000022047f00100000003d25afc0100000002a1d4000100000002a1d400010000000209908201000000020990820100000001714d04010000000167a16e0100000000efc0f40100000000e2b51c0100000000c25218010000000061290c010000000040c608010000000040c60801000000000000000,0x12104000010000000000000612182400000000000001c24306a0000000000000384841000000001c24304800000000002,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,5,7,9,29],⟨[0,1],[]⟩⟩,[(1401,.height 5),(1401,.height 6),(5441,.height 7),(29997,.vote 1 2),(31897,.vote 2 3),(9457,.vote 4 5),(8013,.vote 5 6),(12393,.vote 6 7)],0x10000000909984601000000081dc2bd01000000081dc2bd010000000731ed340100000008be649081000000075a026f01000000074aee9201000000066e2ce601000000064617ab01000000055a4222010000000582575d01000000049681d401000000041e422301000000035a81d501000000038297100100000002bed6c20100000004e6ac4a01000000035f2bae0100000002c3809b01000000029b6b600100000001ffc04d0100000001d7ab120100000001d301390100000001375626010000000140a9d80100000000f07f620100000000502a760100000000783fb10100000000502a7601000000000000000,0x800000020480008c123092080021000090490000000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,31],⟨[0,1],[]⟩⟩,[(978,.height 5),(978,.height 6),(5761,.height 7),(29419,.vote 1 2),(31221,.vote 2 3),(9192,.vote 4 5),(9136,.vote 5 6),(13315,.vote 6 7)],0x100000008b8c55b0100000007dbfc5c0100000007dbfc5c0100000006ff335d0100000008d3b17201000000071b2e7301000000071b2e7301000000063e65740100000006226a5e010000000545a15f0100000005619c75010000000484d376010000000430e234010000000370144b01000000038c0f610100000002cb41780100000004bcc9a201000000033b2dd001000000033b2dd001000000027a5fe701000000027a5fe70100000001b991fe0100000001ee7879010000000149a5a60100000000a7e284010000000037f62c010000000037f62c01000000000000000,0x20000000404800011811184482000210000241120000000000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,39],⟨[0,1],[]⟩⟩,[(6172,.height 6),(8836,.height 7),(42464,.vote 1 2),(25528,.vote 4 5),(5712,.vote 5 6),(2875,.both 1 2),(5750,.both 4 5),(2664,.successor 5)],0x10000000c3708a1410000000ae1f395310000000bb9fd37610000000a58d7a3410000000b66691d010000000980c723410000000a315c374100000009603e95e100000007967103c1000000063546dbc100000006a5faac31000000053cadce610000000796734db100000006354b6fa100000004993730010000000372e9640100000006e5f2d32100000004d42a6f610000000584bf836100000004d42f034100000002c25d77c10000000211c863c10000000372f4d5b100000001612a2801000000049944eba10000000372f4d5b10000000211bf3c0100000001612a28010000000161334fc1000000000000000,0x2002080000018000000180a41800000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,47],⟨[0,1],[]⟩⟩,[(6191,.height 6),(8862,.height 7),(41387,.vote 1 2),(26241,.vote 4 5),(5998,.vote 5 6),(2883,.both 1 2),(5767,.both 4 5),(2671,.successor 5)],0x10000000c577588810000000b0155cbf10000000c1fd25f710000000aa443b7e10000000b8622ff81000000099f160c810000000a50200b91000000096f0d74b100000007f922e331000000067d949d2100000006b69589d100000005485e59f10000000821379521000000063a1f631100000004d7e1ab010000000375a1310100000006eb1d096100000004d7c68fa10000000588d79cd100000004d7bedb2100000002c4689a910000000213503a6100000003759ee4b10000000162407a0100000003759ee4b10000000162407a0100000001623ea361000000000000000,0x2001480000018000000381ad5300000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,55],⟨[0,1],[]⟩⟩,[(4540,.height 6),(4540,.height 7),(41220,.vote 1 2),(6818,.vote 3 4),(32277,.vote 4 5),(10606,.vote 5 6)],0x100000009e517ae0100000008e14fc6010000000922072801000000081e3f40010000000922072801000000071a775801000000071a7758010000000616af70010000000594cb7c0100000004910394010000000512e78801000000040f1fa00100000004910394010000000361efb0010000000361efb001000000028973c401000000040f1fa001000000030b57b801000000030b57b801000000028973c40100000002078fd0010000000185abdc010000000185abdc010000000103c7e8010000000185abdc010000000103c7e801000000000000000,0x2000000000000188000000000000000102a40000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,63],⟨[0,1],[]⟩⟩,[(4621,.height 6),(6410,.height 7),(50350,.vote 1 2),(33352,.vote 4 5),(5267,.vote 5 6)],0x10000000abfafa4010000000984162f010000000963f70a0100000008487cba0100000009811d328100000008546f5201000000081254b681000000073269b701000000072c4231a100000005d149d00100000005f6d0420100000004bb36cd010000000576dfd101000000042d0f330100000004509919810000000314ffa48100000005bb21f001000000044c597401000000044c5974010000000394f5360100000002dd90f80100000002262cba0100000002262cba01000000016ec87c0100000001086a6e01000000000000000,0x40000000000004400000000000000010090000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,5,7,9,73],⟨[0,1],[]⟩⟩,[(27826,.height 7),(12360,.vote 5 6),(12353,.both 1 2),(8191,.successor 3),(12286,.gap 4 6),(11445,.both 5 6),(15540,.successor 6)],0x1000000128fea377100000011d98d3f410000001760844e61000000107a0e36b100000017d896d9c10000001079eedf910000001600e5eeb10000000f1a75a4f10000001081b606c10000000afc080c310000000f221d7501000000099c7548610000000afc050211000000092750ccd1000000057dff9a11000000041e787221000000121f4da3a10000000c5b8cd8d100000013434d93f10000000c5b90b9310000000c647f4c5100000006dd8a8ea100000006dd86c20100000002bf02b4010000000c9356467100000006dd883d310000000c647f4c5100000006dd8a8ea100000006e5325eb100000002bf05be2100000002bf02b401000000000000000,0xa60000,5⟩,
  ⟨⟨[0,0,1,1,5,7,9,75],⟨[0,1],[]⟩⟩,[(26717,.height 7),(15853,.vote 5 6),(11860,.both 1 2),(7864,.successor 3),(11796,.gap 4 6),(10989,.both 5 6),(14921,.successor 6)],0x100000011d28b06a10000001123695be10000001671e7af910000000fd1e789f100000016e57767a10000000fd20632b100000015208486610000000e807f50310000000fd93d57a10000000a8bf311b10000000e87d51de1000000093a85c7610000000a8be8f09100000008c9f461510000000545f7009100000003f47f95210000001158fe95910000000bdd7cc1d1000000127d215a510000000bdd6f8db10000000be4c55b5100000006977b156100000006976e6c0100000002a2f8f8010000000697806b5100000006977b156100000002a303192100000002a2f8f801000000000000000,0x5300000,5⟩,
  ⟨⟨[0,0,1,1,5,7,9,77],⟨[0,1],[]⟩⟩,[(28721,.height 7),(6784,.vote 5 6),(16095,.both 1 2),(8292,.successor 3),(12626,.gap 4 6),(11761,.both 5 6),(15721,.successor 6)],0x100000012089768b100000011ae70aae100000019047c200100000010f97e6a5100000018d8abab0100000010456993f1000000179b7509110000000f906cd39100000011d23604010000000b549225710000001069246d4100000009eb760ee10000000b549a71d1000000097694bf9100000005afac19d100000004467b03a1000000167579eec10000000d92cb1c0100000015079b31310000000cd32599710000000dcffb74310000000728dfb3810000000728ea130100000002e7ddb0010000000dafe1ae31000000070e1f8e8100000007e6d7283100000002d26edfa100000002d2772c01000000000000000,0x12000,4⟩,
  ⟨⟨[0,0,1,1,5,7,9,79],⟨[0,1],[]⟩⟩,[(28432,.height 7),(11707,.vote 5 6),(16345,.both 1 2),(6999,.successor 3),(12086,.gap 4 6),(11259,.both 5 6),(13171,.successor 6)],0x1000000117af97f21000000110bc6e07100000018867f8d4100000010904a3dc10000001826f6af410000000fb2120421000000172ccab0f10000000f36917381000000119963cb810000000b29263ed1000000103fab014100000009cf6986a10000000b291e62f1000000097a5fbf3100000005c1fc5af1000000046837c6e100000016ca11d8b10000000e0eee92810000001589f63bb10000000d389b8ad10000000e6f204b0100000007a40c595100000007a402868100000003693dce0100000006c0f45cd100000002b398dfe100000002b3910401000000000000000,0x12000000,4⟩,
  ⟨⟨[0,0,1,1,5,7,9,93],⟨[0,1],[]⟩⟩,[(24711,.height 7),(12564,.vote 4 5),(24669,.vote 5 6),(9249,.both 1 2),(5154,.successor 3),(14403,.both 5 6),(9249,.successor 6)],0x100000014e6f78de100000013d38085b100000017e08e57410000001285adaa8100000017e32ac3810000001219138de10000001626215f7100000010cb437a41000000134339e0810000000dd2f039510000001188cfb0410000000c1888d0a100000008a3d7a54100000006e975551100000006e9798071000000052f17a6e1000000142d971d510000000e3a64788100000012524f07910000000cec919d510000000dd54048d100000008a3d46711000000052f1d36010000000374be2401000000072aa32a110000000374b894e1000000000000000,0x124200000,4⟩,
  ⟨⟨[0,0,1,1,5,7,9,95],⟨[0,1],[]⟩⟩,[(24141,.height 7),(16321,.vote 4 5),(22361,.vote 5 6),(9036,.both 1 2),(5035,.successor 3),(14071,.both 5 6),(9036,.successor 6)],0x10000001519250ef1000000140c0a86b100000017c753d6b100000012c5f08ae100000017e11febe1000000125bea342100000016173384210000001115ce9ea100000012d177f0e10000000d8147651100000011215604a10000000bd123df210000000870cbc14100000006c0a54c3100000006c0a2e5b100000005107c2c610000001408ca0a510000000e5a1e2fe100000012463913710000000d140434110000000dc0fe2b010000000870cd9f31000000051078f901000000036050a601000000036053d961000000000000000,0x90400000,4⟩,
  ⟨⟨[0,0,1,1,5,7,9,111],⟨[0,1],[]⟩⟩,[(26288,.height 7),(9298,.vote 4 5),(22353,.vote 5 6),(10515,.both 1 2),(5258,.successor 3),(15773,.gap 4 6),(10515,.successor 6)],0x100000014106ee5f100000012f9b54761000000175f7ed2b100000011a09eb681000000179255290100000011364f6ae1000000159c154cb10000000fdd402d010000000edcc064e10000000a938b1a810000000d195e31e100000008d03b37010000000e1a1fe5010000000bc064ed01000000070d0c49010000000549c00f01000000140c05f3010000000daff8e1e10000001223286c110000000c56e251010000000992f902e10000000549ceb50100000008d0588301000000038689ce01000000038689ce01000000000000000,0x100800000,4⟩,
  ⟨⟨[0,0,1,1,5,7,9,127],⟨[0,1],[]⟩⟩,[(22712,.height 7),(18029,.vote 1 2),(12368,.vote 4 5),(46891,.vote 5 6)],0x100000018eaefd001000000166124280100000015b037300100000013d758800100000018eaefd00100000013d758800100000013266b8801000000114d8cd80100000011c49198010000000f3ac5f0010000000f3ac5f0010000000cb0fa48010000000cb0fa48010000000a272ea0010000000a272ea001000000079d62f80100000013d75880010000000ec3c130010000000e12d438010000000c39f588010000000a272ea001000000079d62f801000000079d62f8010000000513975001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,5,7,11,2],⟨[0,1],[]⟩⟩,[(8314,.height 7),(32518,.vote 1 2),(16074,.vote 4 5),(11948,.vote 5 6),(18281,.vote 6 7),(169,.successor 3),(2462,.both 4 5),(4586,.both 5 6),(5648,.nested 6 7)],0x1000000089de16901000000078c73da01000000068bf5816100000006855a39e100000008c67645c100000006f466bfc100000005cd5546a100000005ed53ed81000000049c3412a1000000042728e62100000003f0eb03e1000000038f30358100000003c1b8eba100000002f76396c1000000026032c32100000001c847ae410000000390f4270100000002f5abdc71000000017ba8e541000000017bb9e7f100000000988cbc010000000556db5f010000000491b42e0100000003d6e0ebe10000000445ed71c1000000038b20fd8100000002113c542100000001c58a018100000001f812b7a1000000017a03c0c100000000e2d2ed2100000000972e36410000000234cbb3e100000001c5965ac100000000972d950100000000973b30c1000000000000000,0xe38480080000000000c0000000000006080891040000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,3],⟨[0,1],[]⟩⟩,[(8412,.height 7),(31795,.vote 1 2),(16390,.vote 4 5),(12429,.vote 5 6),(18627,.vote 6 7),(162,.successor 3),(2363,.both 4 5),(4402,.both 5 6),(5422,.nested 6 7)],0x1000000087f9e91c100000007ba5dbe4100000006c4272b1100000006b179ca4100000008f436d381000000071c2537810000000600e7b9d100000006134494e100000004cf9b51310000000452ea6041000000041ee5f7f100000003b4bbcda100000003e52b6bd100000003169fcba10000000285815e2100000001e7596e41000000039153955100000002f61bf7a1000000018b443f61000000018b4c8ad100000000ab16d4010000000462eb9a4100000003af931041000000041a3e7d810000000366e944e100000001fc1a7a4100000001b37751a100000001e3e6efd1000000016ae6b9a100000000d9c84c2100000000912bc641000000021e2547a100000001b365f22100000000911fc52100000000912667e1000000000000000,0x38e12002000000000018000000000007040224410000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,5],⟨[0,1],[]⟩⟩,[(2819,.height 4),(2819,.height 5),(6758,.height 7),(35246,.vote 1 2),(15458,.vote 4 5),(13701,.vote 5 6),(20380,.vote 6 7),(100,.successor 3),(2719,.both 6 7)],0x10000000b1b87fbb100000009bbbd63b1000000097685db11000000085bf1abe10000000bb15e9ea100000008f1c96ea10000000895b305410000000791fed6a100000006a00f8ab100000005857b5b8100000005caae64e100000004bb8ac5e100000004f1526b6100000003f19f3f61000000035052fd21000000028664a721000000049b38a341000000038c13e47100000001f8d1077100000001f8d1077100000000f28c7a6100000004b9c77731000000041879853100000004523ade9100000003c7cced2100000002d5dda13100000002348faf310000000279c2b89100000001e3e556c10000000219acfc410000000193400d7100000000f1f3cb3100000000a14bb26100000001e3e9d60100000000a14df20100000000a14df201000000000000000,0x86240000000006000000000308900080000200000020000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,7],⟨[0,1],[]⟩⟩,[(1576,.height 4),(1576,.height 5),(6215,.height 7),(30208,.vote 1 2),(18352,.vote 4 5),(15756,.vote 5 6),(24741,.vote 6 7),(56,.successor 3),(1520,.both 6 7)],0x10000000934a36a01000000082a3f9d0100000007f6c41f01000000071fd9c30100000009885e7901000000077396df010000000733525501000000066933120100000005db93e50100000004fe450301000000051e8abb010000000447a26c010000000465b73401000000038ec986010000000336de330100000002803fb601000000038748d20100000002a9f9f00100000001c766d00100000001c766d00100000001130af001000000024a288b01000000021d075201000000013b9ebb01000000010e819c01000000012c96640100000000e16db781000000008742db01000000005a29d601000000010e89d001000000005a2df001000000005a2df001000000000000000,0x3b2ecb0d2010402000000000000e200000000000007470862c4140800200030000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,11,9],⟨[0,1],[]⟩⟩,[(1026,.height 4),(9676,.height 7),(30114,.vote 1 2),(32916,.vote 2 3),(6778,.vote 4 5),(6039,.vote 6 7),(2149,.both 4 5),(4960,.both 5 6),(6343,.nested 6 7)],0x10000000911f5f45100000007dfc62a51000000078be1b3b100000006c10e3c7100000008b39ea9110000000726101191000000071846e98100000005f5d35491000000051e7861910000000435bef03100000004a4f9ebf100000003b9a340c10000000435b2a23100000003b998ffc1000000028b4ac941000000023c2a4481000000048a86095100000003b9a60df100000001dcd378a100000001dcc937a100000000beb73e0100000005df04ad01000000048a8cd911000000047243089100000003b9abbb110000000268d431f100000001dcd925c100000001dccee4c100000000bebbc88100000002d3feea41000000023c34006100000000bebebc2100000000beb68821000000000000000,0x1c021000000000030a304600000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,5,7,11,11],⟨[0,1],[]⟩⟩,[(8249,.height 7),(28829,.vote 1 2),(38273,.vote 2 3),(4660,.vote 4 5),(10446,.vote 6 7),(1870,.both 4 5),(3484,.both 5 6),(4189,.nested 6 7)],0x100000007a02430e100000006b422b5e1000000064d040a41000000059054b6f1000000064612bb41000000057f5b14c100000005760f895100000004d9fe06e100000004944c4f2100000003e0ed5f6100000003e9fb1071000000036405ec1100000003e0ebbf21000000036404913100000002a696318100000002438c1f01000000035cc475c100000002d127c71100000001b1fb975100000001b1fa3c7100000000e850a80100000002b4220c21000000023e6877d1000000011f3c4811000000011f3aed310000000072eacf0100000001ad18a5c100000001589bf7410000000072df04410000000072ddeec1000000000000000,0x860442200000002000043010d10d0000000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,11,13],⟨[0,1],[]⟩⟩,[(1359,.height 4),(1359,.height 5),(6147,.height 7),(26322,.vote 1 2),(47269,.vote 2 3),(2469,.vote 4 5),(13811,.vote 6 7),(1265,.both 6 7)],0x1000000083847a141000000073aa66e410000000671f3b9910000000583bfde110000000659c65181000000055ece1b510000000589f4d6a1000000048d5901c10000000519d6e9a10000000441c2d541000000044714cee100000003705538e10000000441c2d54100000003705538e10000000331978a4100000002870b8ae1000000035e39bbb1000000028772a88100000001b83219a100000001b83219a1000000011caba5a100000001e62eabc10000000184bd6901000000010abf1b3100000000c255580100000000c2555801000000004db43fa100000000e949ae01000000004dc33a01000000004dc33a01000000000000000,0x6441000a1408040000001008000086810d0508200000000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,11,15],⟨[0,1],[]⟩⟩,[(747,.height 4),(747,.height 5),(5748,.height 7),(24331,.vote 1 2),(48526,.vote 2 3),(2905,.vote 4 5),(263,.vote 5 6),(16038,.vote 6 7),(696,.both 6 7)],0x100000006ee654b01000000061f334d010000000550014f010000000480cf510100000005392a4c01000000046b6efb810000000480cf510100000003b48aae01000000047a49650100000003c076980100000003c0769801000000030991260100000003a9e3c90100000002f2fe570100000003144972010000000272c3310100000002b38ad58100000001f9b92d0100000001797e070100000001797e0701000000012401430100000000ec4d944100000000762837c1000000006aded041000000002ac0ab0100000000803b2601000000002abe6201000000002abe6201000000000000000,0x41b2042c140e09018b04f408205000000000c000004190084c5066080b10480600000800000040000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,11,21],⟨[0,1],[2]⟩⟩,[(40281,.vote 1 2),(11820,.vote 4 5),(14961,.vote 5 6),(10328,.vote 6 7),(117,.both 1 2),(401,.successor 3),(3680,.both 5 6),(7230,.both 6 7),(11181,.late 2 8)],0x10000000bad63e2110000000a7c90b921000000090f1bd291000000093f2493010000000b4937c561000000098b43910100000007ec10a641000000084dd8428100000007471661a10000000698f043010000000627e88c0100000005a7a5a1c100000004088d2dc10000000326785c2100000003d453b24100000002e30ac0410000000463d32681000000039770fd61000000025b2abc71000000016252176100000001007c3ac100000003452576a100000003173d756100000002a635be6100000002a630f18100000001531d1f6100000000e2124ac100000000e20c5c01000000000000000,0x20000001200000000000000000004100000,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,21],⟨[0,1,2],[]⟩⟩,[(1245,.height 5),(1245,.height 6),(4067,.height 7),(33848,.vote 1 2),(5215,.vote 3 4),(22005,.vote 4 5),(17807,.vote 5 6),(14567,.vote 6 7)],0x1000000071374e9010000000739da0301000000067e411c010000000739da030100000005c2a8350100000005c2a8350100000005070f4e0100000004e370a7010000000427d7c001000000044b766701000000038fdd80010000000325018b01000000028d074b0100000002b0a5f2010000000218abb20100000002a7264e01000000020f2c0e01000000017731ce01000000015d12cb0100000000e8b73201000000014093df0100000000f9569101000000011cf5380100000000d5b7ea01000000006adbf50100000000473d4e0100000000473d4e01000000000000000,0xc000080000000000241a104800244000000012282420400000000000000006,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,5,7,11,23],⟨[0,1],[2]⟩⟩,[(42437,.vote 1 2),(11337,.vote 4 5),(14424,.vote 5 6),(7373,.vote 6 7),(432,.successor 3),(4028,.both 5 6),(7726,.both 6 7),(193,.late 2 7),(12050,.late 2 8)],0x10000000ccfd2ab010000000b7de8520100000009ab6f67b10000000a1bbe3dc10000000c5de4e0410000000a76411a610000000879d134c10000000914179e0100000007cb428701000000073588824100000006922d6ee1000000062de3124100000004698dde81000000037228c1a1000000042ed480010000000327303fc100000004d46c1e6100000003edf0a32100000002932c8451000000018360e7610000000117ea1ec10000000361d516a100000002e624b60100000001730b332100000000f75c024100000000f76cb181000000000000000,0x30000001000000014400000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,23],⟨[0,1,2],[]⟩⟩,[(608,.height 5),(608,.height 6),(4063,.height 7),(30886,.vote 1 2),(6562,.vote 3 4),(20904,.vote 4 5),(21570,.vote 5 6),(14800,.vote 6 7)],0x10000000614ff4f010000000614ff4f01000000057df6c2010000000614ff4f0100000004e6ee350100000004e6ee3501000000044fe5a801000000043e80880100000003a777fb0100000003b8dd1b010000000321d48e0100000002eda52e01000000026801c101000000027966e10100000001f3c37401000000023957f40100000001b3b48701000000012e111a01000000015cbae70100000000e87c9a010000000079c3e00100000000685ec00100000000342f60010000000022ca40010000000022ca4001000000000000000,0x1200000c60300000000000bff0090c27f2400a03098840ff80000013ff8848b09ff9200280c0000ff800002fff800000000006,23⟩,
  ⟨⟨[0,0,1,1,5,7,11,29],⟨[0,1],[2]⟩⟩,[(41907,.vote 1 2),(11885,.vote 4 5),(14853,.vote 5 6),(7653,.vote 6 7),(4087,.both 5 6),(7614,.both 6 7),(12001,.late 2 8)],0x10000000c10d1fe410000000ab9780b410000000937567521000000096ab63ff10000000c90f1f9610000000a9ab6b6c100000008837dd5d1000000093359eb6100000007411b328100000006aad20a9100000006cff0b62100000006423fb5e100000004486b7d71000000037e9a9f8100000003eaedd53100000003311fcfa100000004e605592100000003fc2c12d1000000029b9f132100000001888ce361000000011b0c62c100000002f1455c8100000002f11a8da100000000fb070a2100000000fb0c7961000000000000000,0x1000000000000000144000,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,29],⟨[0,1,2],[]⟩⟩,[(547,.height 5),(547,.height 6),(5619,.height 7),(37687,.vote 1 2),(18678,.vote 4 5),(22366,.vote 5 6),(14556,.vote 6 7)],0x100000007130e5f0100000007130e5f010000000652fee40100000007e2c433010000000662a53d010000000662a53d0100000005a295c2010000000592ef690100000004d2dfee0100000004e2864701000000042276cc0100000003f383c10100000003431a9f010000000352c0f80100000002a257d60100000002e0f13a01000000023088180100000001801ef60100000001e2485b010000000141859201000000007d32c801000000005de61601000000001f4cb201000000001f4cb201000000000000000,0x2400000000000000448454c00b070000700000e2423480160e0070003c000000006,10⟩,
  ⟨⟨[0,0,1,1,5,7,11,31],⟨[0,1],[2]⟩⟩,[(40659,.vote 1 2),(3176,.vote 2 3),(11769,.vote 4 5),(12953,.vote 5 6),(6216,.vote 6 7),(4350,.both 5 6),(8104,.both 6 7),(12774,.late 2 8)],0x10000000cd7d0bb810000000b6a59298100000009cf58d0410000000a060753e10000000d2ccc89a10000000b499800410000000934cb930100000009cb15cdc100000007b8c41c810000000718ccb721000000071e36df4100000006a97a7741000000048f18f36100000003b8461841000000042b921a610000000365c9dfc10000000536cc1601000000043de15e6100000002c6a20a3100000001a1deee81000000012d4d75010000000321921841000000010b2ef5c1000000010b342cc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,31],⟨[0,1,2],[3]⟩⟩,[(49238,.vote 1 2),(10649,.vote 4 5),(12513,.vote 5 6),(4188,.vote 6 7),(173,.successor 4),(4676,.both 5 6),(4711,.both 6 7),(4294,.late 3 7),(9557,.late 3 8)],0x10000000c0c6edc610000000a59f771010000000a8eef6da10000000d87f1e1310000000b444ade510000000993b5944100000009b30e21a1000000080c6a40210000000763d35081000000074628636100000006bb36d46100000004e4e059a100000003ed2adb9100000004417f8601000000035d9848a1000000057e81efb1000000047cdd0bf100000002ce0a905100000001aecaa7b1000000011f344b61000000035d99f241000000011f2fb1e1000000011f3a8e81000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,5,7,11,31],⟨[0,1,2,3],[]⟩⟩,[(4099,.height 5),(4099,.height 6),(4099,.height 7),(67532,.vote 1 2),(11032,.vote 4 5),(9002,.vote 5 6),(137,.both 1 2)],0x1000000095e2db4a1000000083eeb82010000000af87303e10000000837a82ca1000000080464d7c100000006df1997010000000747045fc100000005cd76520100000005fcf7fba10000000494bbba010000000408015c01000000030dd27c010000000334e9cf01000000024a5ddd01000000048d7864a100000003aa2fc801000000024a5ddd01000000015fd1eb0100000000ea8bf20100000002bfa3d60100000000ea8bf20100000000ea8bf201000000000000000,0x180000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,39],⟨[0,1],[]⟩⟩,[(1617,.height 6),(7922,.height 7),(53096,.vote 1 2),(36193,.vote 4 5),(1103,.vote 5 6),(69,.both 4 5)],0x100000007fdcfae4100000006ece5f54100000006eac7713100000005dc46866100000008ddf19c4100000006bea2b24100000006bc842e3100000005ae03436100000004c8a9b51100000003b9de8021000000049a667211000000038b9b3d2100000002bb72d771000000028b11106100000002ac9d3b01000000027e59f801000000054c889a41000000046a2c6e6100000002a44aee2100000001cdc6fc4100000001c54cec010000000095625d510000000065009641000000008ac9c901000000005c86860100000000043d0821000000000000000,0x2300000000000080e214160700000000010000000,9⟩,
  ⟨⟨[0,0,1,1,5,7,11,47],⟨[0,1],[]⟩⟩,[(154,.height 6),(9215,.height 7),(50538,.vote 1 2),(37300,.vote 4 5),(2723,.vote 6 7),(70,.both 4 5)],0x1000000094e9414f100000008428779f10000000840055e410000000736c63cb1000000094e9736810000000737686081000000073541ffa1000000062ba723410000000627a0ca81000000051e164b31000000051cdd6be10000000412f731c10000000424b443d100000003168147f10000000416ad3801000000030aa09d01000000062a716581000000052318164100000003133800c10000000217e2dd81000000020f495a01000000001063c5310000000008cfdc0100000000044cc1c1000000000000000,0x3120e00000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,11,55],⟨[0,1],[]⟩⟩,[(2280,.height 6),(6468,.height 7),(37840,.vote 1 2),(6876,.vote 3 4),(42162,.vote 4 5),(4374,.vote 5 6)],0x1000000091971e401000000081f29a0010000000854b89001000000075a704c010000000854b89001000000066028080100000006602808010000000565dfc40100000004acd2b80100000003b28a7401000000046b97800100000003714f3c010000000519fff001000000036a36d40100000002b84230010000000271b4aa0100000004564e4801000000039d413c01000000022b272401000000022b27240100000001721a180100000000c3b1a8010000000082767001000000000000000,0x1c04d20000000000002062000000000007019a4600000000000000000000008000000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,11,63],⟨[0,1],[]⟩⟩,[(9,.height 6),(8669,.height 7),(39684,.vote 1 2),(9354,.vote 3 4),(40605,.vote 4 5),(1679,.vote 6 7)],0x1000000093f61ce0100000008471a3c010000000852dc7d01000000075a94eb010000000852dc7d0100000006624d590100000006624d5901000000056a05c701000000056a05c7010000000471be35010000000471be3501000000037976a301000000056a05c701000000037976a301000000037976a30100000002812f110100000005d021ea0100000004d81c430100000002e810f50100000002e810f50100000001f00b4e01000000000083d601000000000000000,0x60000020000000000200000000000204d2400000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,75],⟨[0,1],[]⟩⟩,[(16497,.height 7),(8769,.vote 1 2),(20161,.vote 4 5),(14030,.vote 5 6),(6194,.both 1 2),(4845,.successor 3),(7268,.both 4 5),(13541,.both 5 6),(8695,.successor 6)],0x10000000da33935e10000000d14180a810000000f697eb1c10000000c34e8d8d10000000eadbb77210000000c34f363e10000000b0922fd810000000b55c2442100000009dd00b4a100000006f9a081b100000006d35cf9c1000000061a7610e100000006f99ca59100000005d014cb91000000037cca2d11000000029d9be02100000008b83eb9b100000008b84012b1000000045c1e3941000000045c19662100000001be6f1c01000000053b5cb671000000053b5dbfc100000001be75dea100000001be720281000000000000000,0xa60914820000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,79],⟨[0,1],[]⟩⟩,[(16667,.height 7),(11078,.vote 1 2),(18413,.vote 4 5),(10355,.vote 5 6),(8785,.both 1 2),(4895,.successor 3),(7343,.both 4 5),(13680,.both 5 6),(8785,.successor 6)],0x10000000cf3a713910000000cb0aadd6100000010bcf411710000000c552865210000000ebabccaa10000000bcf3e77610000000c5cbe9ed10000000b73b87b210000000a924cfad1000000070c123e610000000780a250d1000000062a9b4c61000000070c19dc6100000005df7718910000000386097c0100000002a48b8201000000092aa560a100000008cf22e86100000004678af2f1000000046794787100000001c302fc01000000054918f12100000001c305c66100000001c30d6461000000000000000,0x12024000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,95],⟨[0,1],[]⟩⟩,[(15546,.height 7),(24134,.vote 1 2),(14734,.vote 4 5),(21645,.vote 5 6),(5819,.both 1 2),(3242,.successor 3),(9061,.both 5 6),(5819,.successor 6)],0x10000000e4b6556110000000d9e1852010000000fc8dbdd010000000ccc1ce1310000000f78ee35110000000c87f1a9510000000d01c9d9810000000bb5ef04710000000c1e46530100000008b25c5e310000000995059621000000079c274d61000000056f7efbc100000004593cb621000000045931e8110000000342ee6f210000000984503e2100000008b254cd51000000056f7513a10000000342e00701000000022c955a01000000022c951c21000000000000000,0x904000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,5,7,11,111],⟨[0,1],[]⟩⟩,[(16176,.height 7),(25344,.vote 1 2),(14452,.vote 4 5),(23266,.vote 5 6),(193,.successor 0),(5142,.both 1 2),(9,.successor 3),(10459,.both 4 5),(4715,.successor 5),(242,.both 5 6)],0x10000000dd420ff510000000c92f2db310000000dd642d2c10000000c92ee5bf10000000f251210410000000b5cbc66c10000000c92f7f2d10000000b51ae50e100000008d04e9f21000000078e07e2f1000000078e0b6b31000000064ccaf6a10000000a1087bf8100000008666c25f1000000050b9a4ba100000003ca5c684100000008fba3616100000008e9e9312100000003d7ada2210000000656d32c51000000028fcdbe01000000028274cbe1000000000000000,0x240420000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,127],⟨[0,1],[]⟩⟩,[(15758,.height 7),(17944,.vote 1 2),(31166,.vote 4 5),(35132,.vote 5 6)],0x1000000119c6664010000000fd98f5a010000000fd98f5a010000000e16b85001000000119c6664010000000e16b850010000000e16b850010000000c53e146010000000c53e146010000000a910a3c010000000a910a3c0100000008ce33320100000008ce333201000000070b5c2801000000070b5c28010000000548851e010000000a910a3c0100000008ce3332010000000548851e010000000548851e010000000385ae1401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,13,2],⟨[0,1],[]⟩⟩,[(2497,.height 4),(2497,.height 5),(6027,.height 7),(31735,.vote 1 2),(16550,.vote 4 5),(12046,.vote 5 6),(26152,.vote 6 7),(89,.successor 3),(2408,.both 6 7)],0x100000009f2e0e60100000008b50c3d8100000008595a788100000007721fdf010000000a683cab0100000007f6b3f30100000007a522c70100000006bdef970100000005dda2548100000004ec4722010000000529797601000000043825ad010000000467d9d30100000003842592c100000002f54f8b0100000002413ce90100000004055b820100000003274eec41000000026c06acc100000001c21c0d4100000001c21c0d4100000000d9354b0100000005483bc981000000047701c68100000003a0b00d81000000042544218100000003591a6b0100000001f40c9b8100000001ac85cc0100000001dc39f201000000016520574100000000d64a4f81000000008ed2530100000001aca37201000000008ee12601000000008ee12601000000000000000,0x49004100000000060000000000000708458080000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,13,3],⟨[0,1],[]⟩⟩,[(2543,.height 4),(2543,.height 5),(6380,.height 7),(32048,.vote 1 2),(16976,.vote 4 5),(12448,.vote 5 6),(24520,.vote 6 7),(90,.successor 3),(2453,.both 6 7)],0x10000000a638512a100000009233548b100000008c5d1b37100000007d36e16a10000000ae59da0e1000000085aad00e100000008079a77c1000000071534b0e10000000630945b710000000533dfb281000000057258cba10000000475a1f8a100000004a61d312100000003b75a81710000000325d448610000000267923a610000000431a384c1000000034771fd21000000028f9db81100000001dbaa8c2100000001dbaa8c2100000000eb057621000000048c19fa1100000003b1d583110000000439146d5100000003691ed86100000001fd4c951100000001b491964100000001e50ccec1000000016bccda2100000000da46a1110000000091874e2100000001b488ee01000000009182fa01000000009182fa01000000000000000,0x920082000000000c00000000000e111202000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,13,5],⟨[0,1],[]⟩⟩,[(5422,.height 4),(13652,.height 7),(16759,.vote 1 2),(14560,.vote 4 5),(7519,.vote 5 6),(14968,.vote 6 7),(13652,.both 1 2),(186,.successor 3),(5051,.both 5 6),(8230,.nested 6 7)],0x10000000cdbbbb6010000000c62a3624100000013166670f10000000d54d985310000000fc29d79810000000b1700a88100000011e0076e210000000c1e7a82610000000d7e8d4a61000000087bcf3e510000000c4833c8a100000007457b3da100000007acefaac1000000060f3a891100000004d904cb7100000003a2bbcce10000000c0f8f1f91000000060f483db100000007c3c30f810000000307a41ed100000003079f920100000001363fd4010000000d623e96e100000007e0ba4b310000000cc6f9fd0100000007457b326100000008a58dfa61000000043defd851000000080a5462a100000003a2bbc1a1000000040a302ec100000003079af71100000001d165397100000001363c24e10000000889277bf100000003a2c6c3c10000000502be067100000001364377e100000001363fd401000000000000000,0x900002001080002002002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,5,7,13,7],⟨[0,1],[]⟩⟩,[(2755,.height 4),(2755,.height 5),(6894,.height 7),(35089,.vote 1 2),(14960,.vote 4 5),(12891,.vote 5 6),(21899,.vote 6 7),(98,.successor 3),(2658,.both 6 7)],0x10000000b361248a100000009d5fe72a1000000097bfe76610000000875e5f2410000000bbd3a8b8100000008fd12df8100000008ae40a68100000007a82cccc100000006b09fb261000000059f596b0100000005e2eb374100000004d1a99a4100000005063fc04100000004040b1eb100000003667155c10000000298cad9c10000000489379c81000000038c1d599100000002c46ef7f10000000202023c910000000202023c9100000000fd908b410000000400db7fa100000003b1ea9fc10000000227df83a100000001d8f7f881000000020d8e1e81000000018a21c29100000000ec87f9a1000000009da9c34100000001d8ed5601000000009da47201000000009da47201000000000000000,0x480000000800000001240040000100000010000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,13,9],⟨[0,1],[]⟩⟩,[(4034,.height 4),(10047,.height 7),(45374,.vote 1 2),(11617,.vote 4 5),(7727,.vote 5 6),(11173,.vote 6 7),(257,.both 1 2),(3758,.both 5 6),(6013,.nested 6 7)],0x10000000bc20dab110000000a371604e100000009e110adc100000008b9c0afa10000000e22b74aa10000000aa4d0f9e10000000a5e99b9810000000904608e4100000006ab8eae21000000058439f2e100000006c3455fa10000000569077741000000053f29bc8100000004822b7651000000033587022100000002b4822c4100000004f58a657100000004822ac8e100000003016cd91100000002411564710000000241117e0100000000e6d3cc01000000092d2a68a1000000069617e3e1000000064fe0a3810000000569115e41000000039b6015a100000002b48c1341000000024119f85100000000e6da94410000000327e39ca100000002b481a181000000015a3da30100000000e6d6eac100000000e6d3cc01000000000000000,0x21010000481100210004902002,6⟩,
  ⟨⟨[0,0,1,1,5,7,13,11],⟨[0,1],[]⟩⟩,[(1681,.height 4),(1681,.height 5),(7152,.height 7),(39249,.vote 1 2),(13831,.vote 4 5),(13340,.vote 5 6),(21501,.vote 6 7),(1566,.both 6 7)],0x10000000a5f53b381000000093284dd8100000009026cda810000000805b607810000000ae071f9410000000886d44d410000000850263d81000000075a05774100000006a8cf2e8100000005ac185b8100000005eff284c100000004f33bb1c1000000050352ca81000000040d32044100000003b2aab58100000002eca1f24100000003ff3ac98100000003007a5d7100000002d336576100000002069844c100000002069844c100000001463838c100000002cad74de10000000241249441000000012093078100000000f079e87100000000603180c1000000012090120100000000603006010000000060300601000000000000000,0x2084080010020002240420001000600000000c1081000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,13,13],⟨[0,1],[]⟩⟩,[(3987,.height 4),(9930,.height 7),(45838,.vote 1 2),(12271,.vote 4 5),(8468,.vote 5 6),(9593,.vote 6 7),(254,.both 1 2),(3714,.both 5 6),(5943,.nested 6 7)],0x10000000b9f0404210000000a18a5f38100000009c3a12801000000089fc163610000000d4e8d1e810000000a3013df010000000a3fb1b54100000008e9809fc10000000697b0ad410000000573cc5e2100000006af1e98c10000000558e8f8c1000000052f8ade810000000474bdf331000000032bfaaae100000002ac74a3c100000004e6b5fc810000000474afd52100000002f86fdf61000000023a57ea91000000023a584d0100000000e4235201000000063d12c4410000000558f357c10000000390a2f9c100000002ac7f02c1000000023a65a63100000000e42dffc1000000031e71c52100000002ac69588100000001562ffa6100000000e423034100000000e4235201000000000000000,0x90440002424401240809224400006,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,5,7,13,15],⟨[0,1],[]⟩⟩,[(2049,.height 4),(2049,.height 5),(2049,.height 6),(5283,.height 7),(42145,.vote 1 2),(13874,.vote 4 5),(13696,.vote 5 6),(18854,.vote 6 7)],0x10000000ad8737c0100000009916faa010000000956d05701000000084a6bd8010000000b4db2220100000008bfaa7e0100000008850b2b010000000778a6ac0100000006c8c8b30100000005bc64340100000005f703870100000004ea9f08010000000511b3ea010000000418d9dc0100000003a39b360100000002d1d60a010000000439cf5c010000000331898d0100000002de321a01000000020c6cee01000000020c6cee01000000012e4bb20100000002bf77e401000000015fbbf20100000001251c9f0100000000753ea601000000015fbbf20100000000753ea60100000000753ea601000000000000000,0x8200400000004904840000084208000092021000400200006,7⟩,
  ⟨⟨[0,0,1,1,5,7,13,21],⟨[0,1],[]⟩⟩,[(1699,.height 5),(1699,.height 6),(4536,.height 7),(28594,.vote 1 2),(6374,.vote 3 4),(23653,.vote 4 5),(17529,.vote 5 6),(15916,.vote 6 7)],0x10000000953a35a010000000870a50001000000089d46c80100000007ba486e01000000089d46c80100000006d74a140100000006d74a140100000005f44bba0100000005c3afe10100000004e0b1870100000005114d6001000000042e4f0601000000039c7b7b0100000002ea18fa01000000031ab4d301000000026852520100000002a8fb0e0100000002785f350100000001f6988d0100000001bdf64281000000018553f80100000001038d500100000001b57aa101000000015442ef010000000184dec8010000000123a716010000000091d38b01000000006137b2010000000091d38b01000000006137b201000000000000000,0x800000000000244240000000010000000000010000000000000000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,13,23],⟨[0,1],[]⟩⟩,[(984,.height 5),(984,.height 6),(3484,.height 7),(14404,.vote 0 1),(33226,.vote 1 2),(3935,.vote 3 4),(16960,.vote 4 5),(13391,.vote 5 6),(12632,.vote 6 7)],0x1000000067b7aa90100000005df7f0501000000060ae5dc01000000056eea3801000000060ae5dc0100000004d2ee940100000004d2ee94010000000436f2f001000000041acbe801000000037ed04401000000039af74c0100000002fefba80100000002aa869001000000022ab1f4010000000246d8fc0100000001c70460010000000237a0800100000001b7cbe40100000001b7cbe4010000000137f74801000000012b08bc0100000000c75b280100000000c511380100000000a8ea3001000000005475180100000000384e100100000000384e1001000000000000000,0x2420000000000000800000000000000302421200000000000400000000000008820000000000000000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,13,29],⟨[0,1],[]⟩⟩,[(1038,.height 5),(1038,.height 6),(4253,.height 7),(17428,.vote 0 1),(38389,.vote 1 2),(15127,.vote 4 5),(12481,.vote 5 6),(10247,.vote 6 7)],0x100000006f7ef03010000000642dc08010000000642dc0801000000058dc90d010000000715a18d0100000005ab7b970100000005ab7b970100000004f6689c0100000004d8b612010000000423a31701000000044155a101000000038c42a60100000003332b0801000000029bca970100000002b97d210100000002221cb001000000021f38f10100000002018667010000000187d88001000000016a25f601000000016d09b50100000000f35bce0100000000ed94500100000000b22f3c01000000003b6514010000000059179e01000000003b651401000000000000000,0x12048000000048122000000000c4812100000004812200000000890244000000000006,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,5,7,13,31],⟨[0,1],[]⟩⟩,[(509,.height 5),(509,.height 6),(4794,.height 7),(16949,.vote 0 1),(37351,.vote 1 2),(14534,.vote 4 5),(13267,.vote 5 6),(12088,.vote 6 7)],0x100000006bf2bc3010000000618e367010000000618e3670100000005729b0b0100000006cdbbca0100000005812b120100000005812b120100000004dae2b60100000004cc52af0100000004260a530100000004349a5a01000000038e51fe010000000362a1e90100000002cae9940100000002d9799b010000000241c14601000000027c01620100000001e4490d0100000001e4490d01000000014c90b801000000019b78ea010000000112509c010000000057602a01000000001d200e01000000001d200e01000000000000000,0x2481200600400062411008200003000003490240203002000304000000400001608000000800001000006,8⟩,
  ⟨⟨[0,0,1,1,5,7,13,39],⟨[0,1],[]⟩⟩,[(7540,.height 6),(10793,.height 7),(36241,.vote 1 2),(24356,.vote 4 5),(10793,.both 1 2),(7023,.both 4 5),(3254,.successor 5)],0x10000000b141a9e710000000a531434c100000010662f1a610000000b841f96b10000000d0e5e70e1000000089a8fd9a10000000d932b8d110000000944df88610000000b042924d1000000074d8ccb8100000008ead40831000000059e1d8d710000000944cd91f1000000079555b991000000059e0e1701000000043688bc8100000009589efbb100000005e5feaa21000000051e1ce0d10000000287254b61000000043679e9f100000001af629201000000059e12469100000004368c3971000000028729d40100000001af71380100000001af655c61000000000000000,0x808000100000635880000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,13,47],⟨[0,1],[]⟩⟩,[(7521,.height 6),(10767,.height 7),(41572,.vote 1 2),(22744,.vote 4 5),(7144,.both 1 2),(7006,.both 4 5),(3246,.successor 5)],0x10000000c62e31e810000000b3313db010000000ed68157610000000b7cea87610000000da7c64e9100000009553c5c910000000c3ce72dc1000000093f15525100000009fd2c51110000000765a3404100000007eae34a51000000059a9468e100000009e0548411000000079097bf2100000005e23e25010000000433e33f01000000083cabef2100000005e258d941000000043c6aa96100000002859621c10000000433e22a7100000001ae5ae6010000000433e22a7100000001ae5ae60100000001ae5a08c1000000000000000,0x222000200000c5440000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,13,55],⟨[0,1],[]⟩⟩,[(6261,.height 6),(7656,.height 7),(55081,.vote 1 2),(30304,.vote 4 5),(697,.slope 6 7)],0x10000000b5aaddd0100000009cc82b6010000000912b64201000000084b9d05010000000b46c5ac01000000082a6f5e0100000007635d7401000000069c44370100000007c6e66901000000068b8b35810000000638bb4201000000050e00a601000000068b8b3581000000050e00a60100000004ecbf770100000003b1916e0100000004aa976e0100000003e37e3101000000031c64f40100000002554bb70100000002554bb701000000018e327a01000000025535be01000000018e23d401000000000000000,0x2000000000000080000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,13,63],⟨[0,1],[]⟩⟩,[(1167,.height 6),(7969,.height 7),(50003,.vote 1 2),(40862,.vote 4 5)],0x1000000086dd73a010000000768752a010000000768752a010000000663131a01000000086dd73a010000000663131a010000000663131a01000000055db10a01000000055db10a0100000004584efa0100000004584efa010000000352ecea0100000004584efa010000000352ecea010000000352ecea01000000024d8ada010000000557f832010000000473f97f01000000038ffacc0100000002abfc190100000002abfc190100000001c7fd66010000000042c6ba01000000000000000,0x50211c00000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,13,77],⟨[0,1],[]⟩⟩,[(8982,.height 4),(22378,.height 7),(23562,.vote 1 2),(1584,.vote 4 5),(7002,.vote 5 6),(20157,.both 1 2),(1482,.successor 3),(2221,.gap 4 6),(10436,.both 5 6),(2196,.successor 6)],0x1000000109fe04e310000000fb424b1c100000018fc79cc91000000104b1707e100000015211f08c10000000dc9f08a8100000017bbd1a3d10000000f0a75dbe10000001230592da10000000b0507a0c100000010efb801a100000009c46d71810000000b0506f44100000009af42ba410000000602f2104100000004c265da8100000018196076c10000000e8b56d6c100000010cccdc35100000008c4d55b2100000008c4d483810000000482d2c4010000000df772d8510000000686954ca1000000086bd7726100000002810b1e8100000002810a7201000000000000000,0x2410000000100000,5⟩,
  ⟨⟨[0,0,1,1,5,7,13,79],⟨[0,1],[]⟩⟩,[(8623,.height 4),(17865,.height 7),(32600,.vote 1 2),(5024,.vote 5 6),(13690,.both 1 2),(3470,.successor 3),(1593,.both 4 5),(11002,.both 5 6),(6132,.successor 6)],0x10000000f5757d2610000000e69413f8100000014af70adf10000000e03c1c301000000114cd2d8610000000bb49227e10000001387e738910000000cdc3390810000000ec87849d10000000965353e010000000da0ea1751000000083da24e6100000009651d1dc100000007e851d39100000004c6974121000000039efad74100000011ad87ff310000000adcfc09410000000bb5b933e1000000062a684011000000062a4a17c1000000029f5e1e0100000005c6470ce1000000024f5baee1000000024f438ea1000000000000000,0x242000048000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,5,7,13,93],⟨[0,1],[]⟩⟩,[(28047,.height 7),(44412,.vote 1 2),(6885,.both 1 2),(6379,.wait 1 2 1),(506,.successor 3),(13771,.both 5 6)],0x1000000129c43aa410000001112463251000000172274d79100000010d857312100000015f4c5ccd10000000f70b6ad5100000015bad002710000000f70b1201100000014fd0893410000000eb2eaecd1000000135622e9010000000cfd92ea010000000a3c9bab4100000008d4f3225100000008172f66f100000006704608e100000018b8fbc911000000107318cfd100000012f1bbe1310000000bf773ced100000009674b17010000000644dcba0100000007f1195e51000000034de651e1000000000000000,0x8000000080000,5⟩,
  ⟨⟨[0,0,1,1,5,7,13,95],⟨[0,1],[]⟩⟩,[(26651,.height 7),(44436,.vote 1 2),(2157,.vote 4 5),(9265,.both 1 2),(3236,.wait 1 2 1),(681,.successor 3),(13182,.both 5 6),(393,.successor 6)],0x10000001278bf1b41000000110ae0d51100000016b87b1a8100000010bcf869d100000015556a09710000000f28194331000000155d5ded910000000f281f1d5100000013f70a24610000000e01232621000000126230d7e10000000c58d9530100000009b60d7681000000085af2fd7100000007adbf85610000000618e8ecc100000017a4a043310000000fbedd9821000000129a9545310000000b4a44a2f100000008cdbe020100000005de7eac010000000329b83cc1000000000000000,0x20000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,13,111],⟨[0,1],[]⟩⟩,[(383,.height 4),(21785,.height 7),(41339,.vote 1 2),(9280,.vote 4 5),(6834,.wait 1 2 1),(13927,.both 4 5),(6452,.successor 5)],0x10000001122fbab710000000f6c4619710000001122e07fb10000000f6c40bed100000012ceba2b110000000db59587910000000f6c30a1e10000000db5902cf10000000a481dcad10000000891752c1100000008916ded0100000006dac49a310000000db57b43610000000b6c97951100000006dab8fc0100000005240abd010000000db580c4110000000bfedf9b2100000006dabe0f310000000524140861000000089172d931000000036d5c7e01000000036d65c961000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,13,127],⟨[0,1],[]⟩⟩,[(21239,.height 7),(49557,.vote 1 2),(2138,.vote 4 5),(27067,.vote 5 6)],0x100000015b8a082010000001358f96d01000000133a63d60100000010f952580100000015b8a0820100000010f952580100000010dabcc1010000000e99ab4301000000109d9193010000000e3dea7e010000000e3dea7e010000000bde4369010000000bde436901000000097e9c5401000000097e9c5401000000071ef53f010000000c1b6e970100000009da5d1901000000097e9c5401000000071ef53f01000000071ef53f0100000004bf4e2a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,15,2],⟨[0,1],[]⟩⟩,[(9752,.height 7),(35304,.vote 1 2),(15117,.vote 4 5),(9077,.vote 5 6),(15616,.vote 6 7),(198,.successor 3),(2896,.both 4 5),(5395,.both 5 6),(6644,.nested 6 7)],0x10000000a19e4ebc100000008d907cec100000007ab4f2ce100000007a45c9a310000000a33467481000000081097488100000006cc2e11c100000006f298c2610000000565c936e100000004dcecff51000000049d50e3c1000000042b215aa100000004666bda4100000003794e249100000002c761467100000002158dd4e10000000379529eb100000001bca1791100000001bcaa088100000000b1d758010000000647c487c1000000055fd316c10000000484138e3100000004f04e3c81000000042b3b6261000000026e7b4b5100000002159b52a10000000250e5d24100000001bcb3c891000000010ac6ea7100000000b1df24e100000002159df3c100000000b1dd08e100000000b1e3e201000000000000000,0x4030800000002000000000060920400000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,3],⟨[0,1],[]⟩⟩,[(9761,.height 7),(34538,.vote 1 2),(15225,.vote 4 5),(9135,.vote 5 6),(16195,.vote 6 7),(198,.successor 3),(2898,.both 4 5),(5399,.both 5 6),(6650,.nested 6 7)],0x100000009bd3bb5c100000008db32b84100000007ad3a1c4100000007a63eeab10000000a35ce358100000008129b338100000006cdedb42100000006f4563ba100000005672e290100000004de2ce3d1000000049e8a88e1000000042c38196100000004677fbaa1000000037a28ca0100000002c81e323100000002161d4c61000000037a0a41a100000001bd0519c100000001bd08471100000000b2034a0100000005612246410000000485301db100000004f18c6681000000042c4913a1000000026f2160d100000002162e3b61000000025175dca100000001bd209101000000010b15f93100000000b216b861000000021604ea8100000000b200caa100000000b2035541000000000000000,0x6100000000800000000609204000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,5],⟨[0,1],[]⟩⟩,[(4517,.height 4),(11373,.height 7),(31738,.vote 1 2),(14684,.vote 4 5),(8136,.vote 5 6),(13150,.vote 6 7),(5183,.both 1 2),(155,.successor 3),(4208,.both 5 6),(6856,.nested 6 7)],0x10000000cbc82b1310000000b9983b3610000000e574a39f10000000b1b2023010000000e3530a8210000000a853ad5610000000d3e94b6710000000a188f120100000009c1a1246100000007113ff30100000008ad62b461000000060eb950010000000664eaaa01000000050c45ec810000000409d6c10100000003075a8c01000000050c5d820100000002862ec1010000000286297b01000000010276fe01000000094af743f1000000069008ac0100000008b37d3f71000000060eb31a0100000005b7c52c6100000003889f7a010000000524c23b610000000307545601000000035d85b00100000002861c71810000000183ad460100000001026c900100000003076d6a0100000001027b3601000000010276fe01000000000000000,0x8000004000c008002001002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,5,7,15,7],⟨[0,1],[]⟩⟩,[(9670,.height 7),(32529,.vote 1 2),(16967,.vote 4 5),(11295,.vote 5 6),(15070,.vote 6 7),(190,.successor 3),(2769,.both 4 5),(5158,.both 5 6),(6353,.nested 6 7)],0x1000000098d16a941000000087ddd114100000007b83ee03100000007a7b2f08100000009d280b20100000007b40d820100000006d8bde73100000006f39b4a21000000057868029100000004eba4020100000004aea5719100000004379959e100000004706827b10000000383b6411100000002d9abdf210000000225ae3541000000036af5157100000001c1cc563100000001c1dc940100000000bdccde01000000045199098100000003fc67d221000000025356f90100000001fe32bfe10000000237018db100000001a936161100000000ff2bb42100000000aa14794100000001fe2a666100000000aa09cd6100000000aa16cba1000000000000000,0x2480400000800000006124420000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,9],⟨[0,1],[]⟩⟩,[(9690,.height 7),(27676,.vote 1 2),(34606,.vote 2 3),(4006,.vote 4 5),(11710,.vote 6 7),(2413,.both 4 5),(4495,.both 5 6),(5404,.nested 6 7)],0x100000008c60ce5d100000007b0d137d1000000076cd14501000000067c7c85d10000000943196d0100000006cb54070100000006b4c7bd1100000005ac7ee58100000005392127d1000000045d84678100000004b67fa0e100000003d7a0d8d1000000045d91f8f100000003d7ac276100000002e33df731000000027eb77661000000035e4cde2100000001ebca85e100000001ebd5d46100000000f53f3401000000050bc0e8a100000003893ab6a100000003636e320100000002e5052f2100000001d6c204e1000000017282d6d100000001728e25610000000094390e6100000001bc97e42100000000942f9d81000000009438a921000000000000000,0x1060100200000402000183022120000001000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,11],⟨[0,1],[]⟩⟩,[(8064,.height 7),(27989,.vote 1 2),(17726,.vote 4 5),(15097,.vote 5 6),(26161,.vote 6 7),(973,.both 4 5),(1812,.both 5 6),(2179,.nested 6 7)],0x100000008c0f8098100000007da41898100000007b4c05e7100000006fb7214e10000000961908c010000000794238c010000000728abff7100000006a98dad6100000005e33bc751000000051e36fe21000000055727685100000004a587f1a1000000044df03e710000000390944a61000000037cc06c8100000002dd46bb01000000027b70b52100000001c82f214100000001c84718410000000150be0e0100000001a8cc4d01000000016695756100000000b34dc7a1000000009572ed21000000003bca9f0100000000b3359861000000003bb889a1000000003bc48521000000000000000,0xc10882000000000000000300000004000000e06380a0080400060000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,13],⟨[0,1],[]⟩⟩,[(9692,.height 7),(39029,.vote 1 2),(13278,.vote 4 5),(11599,.vote 5 6),(16175,.vote 6 7),(2004,.both 4 5),(3734,.both 5 6),(4489,.nested 6 7)],0x100000009868ac3410000000871406f410000000823ffa341000000076c3ddba10000000a91364fc10000000866a1a7c10000000849e3d181000000078994cec100000005f0fd5ac1000000052119b2e100000005d6aa538100000004ee8530c100000004ba489f41000000041c11b4b100000003510ea2a100000002ce8eab410000000341d453c1000000020e0d5dd1000000020e0525210000000129b7d201000000030e28a08100000002e2b586c100000001c4a6f48100000001715dbac10000000133c627b1000000007b1f07410000000171587101000000007b1fac41000000007b191881000000000000000,0x20000000008900840000040810000c22040002,7⟩,
  ⟨⟨[0,0,1,1,5,7,15,15],⟨[0,1],[]⟩⟩,[(8615,.height 7),(31782,.vote 1 2),(15533,.vote 4 5),(15897,.vote 5 6),(22962,.vote 6 7),(1021,.both 4 5),(1902,.both 5 6),(2287,.nested 6 7)],0x1000000095fa8580100000008692e33010000000841d2bab1000000077aff3a8100000009e7811c8100000007fa8cd28100000007aa7a4cf10000000720b960a10000000650932b91000000057d74978100000005b93abdd100000004fa77b061000000049a22ea9100000003cf134ca100000003bea147a10000000312ed534100000002a3a303e100000001e78003c100000001e785f641000000016a17500100000001785c20a100000000bc31c061000000009cd387f1000000003ebeb34100000000bc2006e1000000003eb459e1000000003eb75321000000000000000,0x4480000000008000000000000312110800000010000000100000002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,5,7,15,21],⟨[0,1],[]⟩⟩,[(139,.height 5),(139,.height 6),(4053,.height 7),(14418,.vote 0 1),(32443,.vote 1 2),(3651,.vote 3 4),(16528,.vote 4 5),(14428,.vote 5 6),(14201,.vote 6 7)],0x100000005a39d6e010000000527b43d01000000053b28b50100000004bf3f8401000000053b28b5010000000443565301000000044356530100000003c76d220100000003c3731101000000034789e001000000034b83f10100000002cf9ac00100000002c3ac8d01000000024bbd6d01000000024fb77e0100000001d7c85e01000000016fc1820100000000f7d26201000000015bdf2d0100000000e7ea1e010000000023ca9901000000001bd67701000000001fd088010000000017dc6601000000000bee33010000000007f422010000000007f42201000000000000000,0x100007a4ffa3fd27f87ffc040000000017ffff866850ffffe121fd200ffe8cff87ff81f7b69ffffffffc7e4000003ef76a7fffffff8fd4d0fd0b5fffffffc521ff9007ff49c383f7deed3ffffffffe3f900003fefefdf7bbf7fbff7ff9fffffffff8ffd2217ff0078786fe01800d7fffffc3342c3fffff8487fc803e8ce8ff003ff90217deed1ffffffff1fc8000007ef76b7e7fffffff1fd9a7e85afffffff141ff003ff4800fbddaffffffffe3c0000fefdf7bb53ffffffff1fe900010800005fbddaefcffffffff1fd9a7c85bfffffff083fc00ffd2003ef76bfffffffe3c0000fefdeed1ffffffff8fe90000000001fdfbdda7ffffffff8fd20000000006,55⟩,
  ⟨⟨[0,0,1,1,5,7,15,23],⟨[0,1],[2]⟩⟩,[(49457,.vote 1 2),(11637,.vote 4 5),(11900,.vote 5 6),(5664,.vote 6 7),(189,.successor 3),(5147,.both 5 6),(10482,.late 2 7),(5525,.late 2 8)],0x10000000f2c5503d10000000d67c685d10000000bcc1735a10000000ba33a42c10000000f2956e7810000000c964667210000000ab4b8ba810000000ae75d7b010000000973622b4100000008a4e263d10000000821a83a210000000768cbc9a1000000058e9108f1000000045275f8e100000004f07eb9f100000003b463a9e100000004f09d9eb10000000316611e5100000001da36ed01000000013c249e010000000452623ad100000003b45defa100000001da232ef1000000013c1a6de1000000013c2913e1000000000000000,0x800000002,5⟩,
  ⟨⟨[0,0,1,1,5,7,15,23],⟨[0,1,2],[]⟩⟩,[(1370,.height 5),(1370,.height 6),(3973,.height 7),(34934,.vote 1 2),(5380,.vote 3 4),(22351,.vote 4 5),(16712,.vote 5 6),(13912,.vote 6 7)],0x1000000072f5a060100000007557d350100000006956dba0100000007557d350100000005d55e3f0100000005d55e3f0100000005154ec40100000004ee1c9601000000042e0d1b0100000004553f490100000003952fce01000000031f9944010000000286bbf70100000002adee2501000000021510d8010000000218fc4301000000017e2940810000000155015d0100000000e3563e0100000001125f420100000000eb2d14010000000075968a01000000004e645c01000000004e645c01000000000000000,0x8824000000000404000000000000000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,15,29],⟨[0,1],[2]⟩⟩,[(61229,.vote 1 2),(7971,.vote 4 5),(7281,.vote 5 6),(2263,.vote 6 7),(5218,.both 5 6),(10436,.late 2 7),(5602,.late 2 8)],0x10000000e89c8b4d10000000cbeeee2d100000009e04234c10000000ae4ed00a10000000dc9b1cc610000000b2a84a0a10000000890ab9ee100000009759cd1e10000000890ab9ee10000000858b1633100000007411509010000000704e0a731000000058c7bf7a10000000461e4ed4100000004ad0bbbf1000000038274b191000000050220b821000000032156a21100000001e0d2d20100000001408c8c0100000003dfabbe4100000003c190adc10000000140858f410000000140858f41000000000000000,0x2,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,5,7,15,29],⟨[0,1,2],[]⟩⟩,[(1343,.height 5),(1343,.height 6),(5546,.height 7),(41081,.vote 1 2),(20608,.vote 4 5),(16842,.vote 5 6),(13236,.vote 6 7)],0x100000008263ab50100000008263ab501000000073ab5bd0100000009382c1a010000000761222a010000000761222a0100000006759d3201000000064f30c5010000000563abcd01000000058a183a01000000049e934201000000042b4dfb010000000366357001000000038ca1dd0100000002c7895201000000029c227b0100000001d709f00100000001dc045a01000000013d583c01000000013363680100000000e68a8e01000000004cd8da01000000004cd8da01000000000000000,0x24090000000020480000000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,15,31],⟨[0,1],[2]⟩⟩,[(53911,.vote 1 2),(9576,.vote 4 5),(10224,.vote 5 6),(3786,.vote 6 7),(5524,.both 5 6),(11048,.late 2 7),(5930,.late 2 8)],0x10000001008f090c10000000e2331fac10000000c8224d5210000000c2905a3b10000000f4ce256810000000c865e97410000000af105c4b10000000ab7db79c100000009e6bb83e100000009119416e100000008af151ba100000007e58b6ae100000005dfb2644100000004a39c8681000000052edb726100000003f2c594a1000000054d45734100000003504b57a100000001fcf9da010000000153513c0100000003f9f4518100000001535170810000000153517081000000000000000,0x1000002,5⟩,
  ⟨⟨[0,0,1,1,5,7,15,31],⟨[0,1,2],[]⟩⟩,[(782,.height 5),(782,.height 6),(5933,.height 7),(40158,.vote 1 2),(19935,.vote 4 5),(17697,.vote 5 6),(14712,.vote 6 7)],0x100000007c44be80100000007c44be80100000006edce3d0100000008b1291d0100000007042dc70100000007042dc701000000062db01c0100000006175092010000000540d2e70100000005573271010000000480b4c601000000043d962801000000037d7807010000000393d7910100000002d3b97001000000026d19770100000001acfb560100000001fd3bc50100000001537d2e0100000000863d3c01000000002cbf1401000000002cbf1401000000000000000,0x108120104000003040900000008000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,15,39],⟨[0,1],[]⟩⟩,[(5236,.height 6),(10192,.height 7),(47649,.vote 1 2),(24150,.vote 4 5),(3016,.both 1 2),(5910,.both 4 5),(2738,.successor 5),(1109,.slope 6 7)],0x10000000b8efa9c810000000a323603010000000b76e3f9a100000009b0f308e10000000c0b57fcd1000000087f2d7ad100000009b54ed90100000007ccdcaf910000000731f9ece100000005c32a5bc100000005f42b008100000004855b6f61000000072e29cb310000000612699a210000000450734201000000033c56718100000004f6bb724100000002209e24c1000000038b9d9431000000016b10560100000004ba28f0a1000000038b9d94310000000220988101000000016b105601000000016b0753c1000000000000000,0x30480000400000038698400000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,15,47],⟨[0,1],[]⟩⟩,[(4480,.height 6),(11065,.height 7),(45141,.vote 1 2),(24645,.vote 4 5),(4041,.both 1 2),(5956,.both 4 5),(2759,.successor 5),(1913,.slope 6 7)],0x10000000b46d823710000000a0635b7c10000000bfa1ca7a100000009c3badd410000000bf5fd5741000000085a81d0010000000a0fea9b1100000007dbfa7de1000000079521366100000005dc15918100000006173d64a1000000046822274100000007dc6264a100000005e562544100000004778209810000000309b2938100000005005a7a810000000224b3c381000000039294ada1000000016dcf7601000000039294ada1000000016dcf7601000000016ddaae81000000000000000,0x614800000000000c560c00000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,15,55],⟨[0,1],[]⟩⟩,[(873,.height 6),(9310,.height 7),(40090,.vote 1 2),(6165,.vote 3 4),(39343,.vote 4 5),(4218,.slope 6 7)],0x100000008891b35010000000765c4b0010000000765c4b00100000006426e2b0100000007e29f9401000000059bf28a01000000059bf28a0100000004789c050100000003e6ed190100000002c396940100000003554580010000000231eefb0100000004789c05010000000231eefb0100000001a0400f01000000010e98760100000002d86a9c0100000001b50cc40100000001b50cc40100000001235dd80100000001b4f6cb0100000001234f3201000000000000000,0x1c2200000000008800000000000f19b08000000000000000000000000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,15,63],⟨[0,1],[]⟩⟩,[(2857,.height 6),(8861,.height 7),(44536,.vote 1 2),(41275,.vote 4 5),(2472,.slope 6 7)],0x100000009c2ea2b010000000873a8f901000000088a879641000000072e91d40100000009b3ab1781000000071528b381000000072e91d40100000005c5e78181000000065b942801000000050c52f601000000050c52f60100000003bd11c401000000050c52f60100000003bd11c40100000003bd11c401000000026dd092010000000391f42b0100000002245f4d0100000002245f4d01000000016d94de010000000130ed8601000000000000000,0x30100000000002000000000c4b230000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,15,79],⟨[0,1],[]⟩⟩,[(15569,.height 7),(20544,.vote 1 2),(18292,.vote 4 5),(9258,.vote 5 6),(3922,.both 1 2),(4573,.successor 3),(6859,.both 4 5),(12779,.both 5 6),(8206,.successor 6)],0x10000000d7fff26210000000cbddaf4c10000000d642505210000000b853b2f510000000c75f5e20100000009dfc65781000000097dd2f0110000000ab277bc0100000008d8e7cc1100000006954217b100000005fade12f100000005c289888100000006953e55d1000000057c57c701000000034a9b71f10000000277edc6e1000000083aa31e31000000041d504f31000000041d4b9cd100000001a550720100000004effed96100000001a55633c100000001a55271e1000000000000000,0x12024000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,5,7,15,95],⟨[0,1],[]⟩⟩,[(15698,.height 7),(48063,.vote 1 2),(8966,.vote 4 5),(6165,.vote 5 6),(2808,.both 1 2),(3274,.successor 3),(9150,.both 5 6),(5876,.successor 6)],0x10000000e725244710000000d651c35f10000000e6b5f30610000000bee6c67510000000db3fe03110000000ad5774d110000000b9d46ab610000000ad5794ed10000000b8028c7c100000008c81f592100000008f080068100000007af286841000000057d11828100000004641384f100000004640dc061000000034b0f1ec10000000851f65321000000057d15fef1000000034b076e01000000023204f40100000002320ca4c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,15,111],⟨[0,1],[]⟩⟩,[(213,.height 4),(17997,.height 7),(47424,.vote 1 2),(11433,.vote 4 5),(213,.successor 0),(5786,.both 1 2),(11573,.both 4 5),(5361,.successor 5)],0x10000000e1f3a28710000000cb5a8aa910000000e1f1cbc310000000cb5a663710000000f9afc85810000000b58555d010000000cb59ae3310000000b4c22f7e100000008790b15d1000000070f8fb131000000070f893cd100000005a60c45a10000000b4c2fa421000000096a2db63100000005a6135001000000043c8e7c0100000009e29f8c61000000043c88da21000000070fa3692100000002d309a80100000002d312ac21000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,15,127],⟨[0,1],[]⟩⟩,[(15549,.height 7),(45089,.vote 1 2),(39362,.vote 4 5)],0x10000000fa3be7f010000000de6e238010000000de6e238010000000c2a05f1010000000fa3be7f010000000c2a05f1010000000c2a05f1010000000a6d29aa010000000a6d29aa0100000008b04d630100000008b04d630100000006f3711c0100000008b04d630100000006f3711c0100000006f3711c01000000053694d50100000008b04d6301000000053694d501000000053694d5010000000379b88e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,21,2],⟨[0,1],[]⟩⟩,[(3709,.height 5),(8733,.height 7),(40789,.vote 1 2),(9933,.vote 3 4),(1040,.vote 5 6),(25431,.vote 6 7),(3455,.both 3 4),(1600,.successor 4),(5309,.wait 6 7 7)],0x10000000a8b1f75d100000009202c1da1000000097ab13b310000000810c8c861000000085ef060e1000000065cb2dee100000006afafbc2100000005825f73b100000007afb4e7810000000688eb15d1000000057ef43d61000000047040c4e100000005f82528c1000000036f54714100000004439def51000000029510ef8100000004d7edb5b100000003cd504fb100000002dfa3cd110000000221cf7e710000000221ce70e100000000e06af0c1000000062908c211000000052e4ae241000000048f1d0561000000034b3c944100000002e11ea17100000003e7aa4391000000023f356b0100000002e6aede21000000013e491761000000021292957100000000d43b0e01000000021292957100000000d43b0e0100000000d43a3661000000000000000,0x800800810000000200000040808012000080000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,21,3],⟨[0,1],[]⟩⟩,[(3830,.height 5),(8847,.height 7),(40777,.vote 1 2),(9858,.vote 3 4),(1295,.vote 5 6),(24692,.vote 6 7),(3567,.both 3 4),(1653,.successor 4),(5482,.wait 6 7 7)],0x10000000a94faa51100000009407ff201000000099e062eb1000000082d2ad761000000087f48e781000000067601a38100000006cedfe541000000059972f6f100000007e300a69100000006ab862b91000000059c1cd7c1000000048650bec10000000607e15c610000000373a37a21000000044eae55b1000000029709a50100000004ec27d8f100000003de58fdd100000002e68b6fa1000000022767e161000000022758c3d100000000ddf863810000000559a2324100000004b5494961000000036c9a929100000002ff0817c100000004119d0111000000025b63c60100000002fefc00210000000148b681610000000223c15cf100000000db18de010000000223d3ac7100000000db27840100000000db1b6c61000000000000000,0x80008020100000000000084040090000400000,7⟩,
  ⟨⟨[0,0,1,1,5,7,21,5],⟨[0,1],[]⟩⟩,[(7961,.height 5),(17078,.height 7),(34088,.vote 1 2),(10476,.vote 6 7),(10429,.both 1 2),(7416,.both 3 4),(3435,.successor 4),(9117,.nested 6 7)],0x10000000f6cbd3c310000000df044e6410000001715fa2811000000104fadc5010000000ea9589e610000000a613a3a2100000011467243c10000000b4500424100000013a5e503e10000000d5884bec10000000e3070b69100000008e5ada1e10000000b4501edc1000000071e18cd4100000008e5af062100000005569c4b810000000d6b81de410000000801e69e8100000008d9d296510000000472d487010000000472d5eb4100000001c78836010000000f1415351100000009c957b3410000000a826b242100000005ee67a0410000000d6b8846e10000000801ec1cc100000008d9d814910000000472d91ae100000005ee694bc100000002ab4446410000000472da7f2100000001c78bdf8100000008d9d441d10000000472d5eb41000000052be95c2100000001c788360100000001c7895301000000000000000,0x10000080002,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,5,7,21,7],⟨[0,1],[]⟩⟩,[(4874,.height 5),(6977,.height 6),(4874,.height 7),(46915,.vote 1 2),(10789,.vote 3 4),(18929,.vote 6 7),(4540,.both 3 4),(2103,.successor 4)],0x10000000d8afe9c410000000bb60912010000000c58b3b8c10000000a596992a10000000ab66e670100000007fd3331010000000888a2680100000006e64c6fc100000009ce02aee1000000082baad24100000006e651bc010000000572766c0100000007a031c481000000045b8d6581000000057270bee10000000344ad7401000000066676662100000004e6fd5e4100000003d01fb20100000002b93b360100000002b93588e10000000116e47c0100000005fdd7a2a100000003a19efbc100000004e6fd5e4100000002b93b360100000003d012128100000001a2522f8100000002b93588e10000000116e47c0100000002b93588e10000000116e47c010000000116dff181000000000000000,0x4000004000000004420900010000,6⟩,
  ⟨⟨[0,0,1,1,5,7,21,9],⟨[0,1],[]⟩⟩,[(3343,.height 5),(3343,.height 6),(5315,.height 7),(41557,.vote 1 2),(18186,.vote 3 4),(3519,.vote 5 6),(24738,.vote 6 7)],0x10000000aac1fd4010000000954c5e1010000000954c5e10100000007ed7b1e810000000a78bd880100000007ca09a20100000007fc6098810000000672afaf01000000076f6dd50100000006059e8a8100000006d75d9c01000000056d8e51810000000606a9e00100000004173fb40100000003b79ad701000000031f8a9e0100000004060dd901000000034c7f6801000000030e58c301000000026b44b70100000001c830ab01000000013020720100000004db5f3901000000035ccbc501000000035ccbc501000000029d820b0100000002fd26e801000000023ddd2e01000000011eee970100000000bf49ba01000000011eee970100000000bf49ba01000000000000000,0x1000000100080004010000020000000000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,21,11],⟨[0,1],[]⟩⟩,[(1632,.height 5),(1632,.height 6),(6230,.height 7),(37565,.vote 1 2),(17229,.vote 3 4),(6106,.vote 5 6),(29605,.vote 6 7)],0x10000000945d91401000000083638f201000000083638f201000000071ed0a00100000009424ce00100000007230c9c01000000073629300100000006136c7a01000000070778100100000005f7d7ee0100000006553a2e0100000005459a0c0100000005c926ce01000000040748ca0100000003d897aa01000000032659c80100000003e11e480100000003002f460100000003002f4601000000021f4044010000000216b9a60100000001647bc40100000001a43a20010000000146d7e001000000011826c001000000008c136001000000005d624001000000005d624001000000000000000,0x18000000000000000008100000000081004004080100000000040101000080001000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,21,13],⟨[0,1],[]⟩⟩,[(4566,.height 5),(4566,.height 6),(4566,.height 7),(47873,.vote 1 2),(19860,.vote 3 4),(18567,.vote 6 7)],0x10000000b910b58010000000a092432010000000a09243201000000086b7751010000000b0e68f60100000007fe9aaa0100000007fe9aaa010000000676b3840100000006f955e601000000059cfa36010000000676b38401000000051a57d401000000061f9c98010000000415131001000000039270ae01000000030fce4c01000000046c29fc010000000366e538010000000366e53801000000028d2bea010000000187e72601000000010544c401000000046c29fc010000000366e538010000000366e53801000000028d2bea010000000187e72601000000010544c4010000000187e72601000000010544c401000000000000000,0x10400004204000410000800400000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,21,15],⟨[0,1],[]⟩⟩,[(2587,.height 5),(2587,.height 6),(5663,.height 7),(41431,.vote 1 2),(17897,.vote 3 4),(4501,.vote 5 6),(25334,.vote 6 7)],0x100000009fdb7640100000008c7aad50100000008c7aad501000000078548508100000009dc78a60100000007705f880100000007aa4a3101000000063a52f901000000075d1e550100000005ff5a898100000006bb194801000000055d557c8100000005e0362001000000040824840100000003be20c301000000031c1bb601000000042027000100000003301dc801000000033a1ed101000000024e16030100000001e60f270100000001440a1a0100000002061a470100000001bc16860100000000de0b430100000000940782010000000094078201000000000000000,0x10200000108200410100000010004000000000006,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,5,7,21,21],⟨[0,1],[]⟩⟩,[(8450,.height 5),(2664,.height 6),(13078,.height 7),(39122,.vote 1 2),(6836,.vote 3 4),(8856,.vote 6 7),(8495,.both 1 2),(7871,.both 3 4),(4628,.nested 6 7)],0x10000000ed73747510000000d388953b1000000121de7e6210000000d38754de10000000d5eddc9b10000000971842ef10000000d5ecb875100000009717b0dc10000001407ce84210000000e2a382c910000000e56f2657100000009717e2c81000000097174002100000005aa7b83610000000971755b7100000005aa7b3e010000000d6b9c9ca1000000087fc4419100000008ac7e7a7100000004b8c83e0100000004b8bf6cf100000001e3834c010000000d6b82fa21000000087fae489100000008ac68817100000004b8b5ee8100000004b8ad1d7100000001e374a60100000008ac73e60100000004b8bf6cf100000004df15a66100000001e3834c0100000001e37c3e61000000000000000,0xc0400000102100,6⟩,
  ⟨⟨[0,0,1,1,5,7,21,23],⟨[0,1],[]⟩⟩,[(7190,.height 5),(7190,.height 6),(7190,.height 7),(55629,.vote 1 2),(6734,.vote 3 4),(9369,.vote 6 7),(6698,.both 3 4)],0x100000010479ffd610000000dec9653810000000e0d73b5210000000bccbba8f10000000d681bf0610000000a152060610000000a314bd8a10000000879b854810000000e76c1f0510000000c0da3a6610000000a2da1040100000008091354010000000879bcc4c1000000050a914c41000000080918e05100000004d23ecc0100000009711813f1000000073b64da61000000059ff3ee01000000040489aa0100000004048f3651000000019b6a4401000000073b64da61000000040489aa0100000004048f3651000000019b6a440100000004048f3651000000019b6a4401000000019b6eb441000000000000000,0x800000020210000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,21,29],⟨[0,1],[]⟩⟩,[(6186,.height 5),(6186,.height 6),(6186,.height 7),(45857,.vote 1 2),(27496,.vote 3 4),(8090,.vote 6 7)],0x10000000fab9ca8010000000d98a9ce010000000d98a9ce010000000b6837af010000000efaa10a010000000ad4bb56010000000ad4bb560100000008c1c87c010000000972c41a01000000079acfca0100000008c1c87c0100000006e9d42c01000000084bcb68010000000587dcf00100000004d6e152010000000425e5b40100000005fdda0401000000049be2c801000000049be2c8010000000374ea16010000000212f2da010000000161f73c01000000049be2c8010000000374ea16010000000161f73c010000000212f2da010000000161f73c01000000000000000,0x100820000080200002,6⟩,
  ⟨⟨[0,0,1,1,5,7,21,31],⟨[0,1],[]⟩⟩,[(5430,.height 5),(5430,.height 6),(5430,.height 7),(44939,.vote 1 2),(27621,.vote 3 4),(11149,.vote 6 7)],0x10000000dc158d8010000000bef4952010000000bef4952010000000a035561010000000d25fe56010000000981df4a010000000981df4a0100000007afcfc401000000084b2a460100000006ace3960100000007afcfc401000000061189140100000007483e180100000004dad41001000000043f798e0100000003a41f0c0100000005571c7801000000040bb0b801000000043f798e010000000308c48a0100000001d20f86010000000136b504010000000308c48a010000000136b504010000000136b50401000000000000000,0x10080800000100404000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,21,39],⟨[0,1],[]⟩⟩,[(9189,.height 6),(6419,.height 7),(50330,.vote 1 2),(7388,.vote 3 4),(17925,.vote 4 5),(5979,.both 3 4),(2770,.successor 4)],0x10000000c74c029e10000000ac2c66ed10000000b7a67f9a10000000ac2c1d0a100000009538212f1000000072c8844f1000000072c8449e10000000674de20e1000000089bbff85100000007e419cf5100000005bd31480100000004c853bc0100000007e42a870100000004c85b89310000000674cb7fd100000003963ecd0100000005bd2951e100000004c847cad100000002de98a4010000000226f27b01000000039634d951000000016f4c520100000005059088a10000000226f92ae1000000039634d951000000016f4c5201000000016f445be1000000000000000,0x80000110a01000,6⟩,
  ⟨⟨[0,0,1,1,5,7,21,47],⟨[0,1],[]⟩⟩,[(7106,.height 6),(7106,.height 7),(33431,.vote 1 2),(20591,.vote 3 4),(25393,.vote 4 5),(6373,.both 1 2)],0x10000000a18b660310000000945d69a410000000dd2e689210000000a52f4ae010000000acd4ea661000000076a7bf2210000000ac3c852310000000725bd16010000000974ba1821000000065a6f30010000000845a9b721000000054b5ca8010000000725bd1601000000054b5ca801000000054b5ca80100000003f8857e0100000005c13c36d1000000032d37980100000004b4afa4210000000261e9b2010000000261e9b20100000001969bcc010000000261e9b20100000001969bcc01000000000000000,0x2000000002000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,21,55],⟨[0,1],[]⟩⟩,[(63,.height 6),(12312,.height 7),(53242,.vote 1 2),(18333,.vote 3 4),(15990,.vote 6 7),(59,.both 3 4)],0x10000000dca4aede10000000c685d7bd10000000c5e9f8a010000000b085fb0a10000000c64bdb3f100000009a4038bf1000000099a0614410000000843c63ae100000007f348e09100000006e55668a100000007e699a50100000006da77110100000009a81fe8a100000006e38672e1000000058f7951a1000000058499fa01000000058bde77a10000000429cecbb10000000580ff20010000000420bf580100000002c7bf1fc100000002c07f90010000000009094a5100000000039ada0100000000039fc7e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,21,63],⟨[0,1],[]⟩⟩,[(8802,.height 6),(8802,.height 7),(53452,.vote 1 2),(28944,.vote 3 4)],0x10000001086b298010000000e8f0b0c010000000dc594d4010000000c976380010000000e8f0b0c010000000a9fbbf40100000009d645bc0100000008a814680100000008da71f60100000007de9e300100000007de9e3001000000068ed928010000000ad219820100000006e2ca6a01000000068ed9280100000004eb22de0100000004eb22de0100000003ef4f180100000003ef4f180100000002f37b520100000002f37b520100000001f7a78c0100000001f7a78c01000000000000000,0x40000080,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,5,7,21,85],⟨[0,1],[]⟩⟩,[(28553,.height 7),(37637,.vote 1 2),(5258,.both 1 2),(11421,.both 3 4),(5711,.successor 4),(11421,.both 5 6)],0x100000014bae9b3c1000000124382d571000000172bc30e01000000124390e93100000010c8f10e910000000cc869de110000001098f699310000000cc870e7f100000015ccd0f07100000010e4a61ea10000000f3a0bcea10000000b698d70610000000cc870e7f1000000074d4993b10000000b698d706100000005ee74c221000000164f368f9100000011cb5e46610000000f6193be110000000b673478610000000b673478610000000661d0d6010000000a6343801100000006d9ded9d1000000052f4489d100000002bd8c572100000002bd8c5721000000000000000,0x2000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,21,87],⟨[0,1],[]⟩⟩,[(27631,.height 7),(21348,.vote 1 2),(18302,.vote 3 4),(5088,.both 1 2),(11052,.both 3 4),(5526,.successor 4),(11052,.both 5 6)],0x1000000140f96b68100000011ac917f41000000166c274e8100000011ac8d3841000000103e3903c10000000c5ec479c1000000100fb97d410000000c5ec256410000001518af17c100000010591501810000000ebc4146810000000b0b4a1f810000000c5ec256410000000710f021410000000b0b4a1f8100000005bd77ea8100000018047b7a4100000011383bcd81000000107cf35f210000000b08ecf1e10000000b08ecf1e1000000062d0efa0100000006a13472c100000002a6e1c78100000002a6e1c781000000000000000,0x4001010000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,21,93],⟨[0,1],[]⟩⟩,[(13887,.height 7),(49111,.vote 1 2),(22887,.vote 3 4),(13940,.vote 5 6),(11,.both 1 2),(164,.both 5 6)],0x10000000de7f044810000000c5af754710000000c5c6f4e710000000acdf4e1610000000de9ea49210000000acf33bf610000000ad07603610000000942d1e5c10000000ad45be30100000009465f7c21000000094938e76100000007bb3c80810000000938befb410000000627827941000000062a5f7d21000000049f3c818100000004c61e08f100000004c11d91410000000333c6f301000000032ec4af0100000004a7ee4701000000031a9eda01000000000f18c721000000000a12ea81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,21,95],⟨[0,1],[]⟩⟩,[(13513,.height 7),(49449,.vote 1 2),(22833,.vote 3 4),(14044,.vote 5 6),(161,.both 5 6)],0x10000000d88ed14910000000c0650e9910000000c0650e9910000000a835553d10000000d8a5941a10000000a8520eba10000000a8520eba10000000902db6c710000000a88f48a410000000906585f4100000009087aa2e10000000785de77e100000008f8f7aed100000005fcf5bed100000005ffc55a01000000047f4b72a1000000062743375100000004a08ddb11000000049fe083710000000318ffd1410000000487d4810100000003053856010000000009e3bda1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,21,119],⟨[0,1],[]⟩⟩,[(24630,.height 7),(46658,.vote 1 2),(5137,.successor 2),(14356,.both 3 4),(9219,.successor 4)],0x100000014d950ef4100000012c9ce348100000013093ed4810000001110e851410000000f57f8b4010000000be625a2010000000c2593d3810000000a2d3d5041000000118fbc31810000000f52f1ac010000000aac139f01000000086f49198100000010c9ef45f100000009115b91810000000cdb1b2dc100000006327e9401000000131a644a610000000f428a72c10000000b02ae080100000008420286010000000b2ff7a5a100000005815704010000000371d58081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,21,127],⟨[0,1],[]⟩⟩,[(24540,.height 7),(67455,.vote 1 2),(8004,.vote 3 4)],0x1000000175f27800100000014a10f2c0100000014fca86401000000123e90100100000015f0c2a001000000107491f801000000107491f8010000000db679a401000000107491f8010000000db679a4010000000db679a4010000000af86150010000000f8077bc010000000af86150010000000af8615001000000083a48fc010000000db679a4010000000af86150010000000af8615001000000083a48fc01000000083a48fc01000000057c30a801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,23,2],⟨[0,1],[]⟩⟩,[(12996,.height 7),(40045,.vote 1 2),(6354,.vote 3 4),(21578,.vote 6 7),(4228,.both 3 4),(2114,.successor 4),(4228,.both 5 6),(8457,.nested 6 7)],0x10000000c6fe53c810000000ac87a85010000000addcdc70100000009a3836241000000094bca5901000000075614d9010000000759da22c1000000066d0062c100000008d2ddb251000000079bf8f28100000005fbbd1d610000000512ac50a1000000071a322c81000000040efb2e010000000512ac50a1000000030b3a8a010000000490b7068100000002894ab6a100000002894ab6a10000000103b94201000000075d46f2810000000637b8dc0100000005949e5a4100000003c90c72010000000361d49cc10000000490cd2c8100000002895d2ba1000000038d29c5810000000185ac090100000002895d2ba10000000103c8060100000002894648410000000103b5b6810000000103b5b681000000000000000,0x400200000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,3],⟨[0,1],[]⟩⟩,[(13182,.height 7),(42465,.vote 1 2),(4828,.vote 3 4),(18252,.vote 6 7),(1974,.both 1 2),(4289,.both 3 4),(2144,.successor 4),(4289,.both 5 6),(8578,.nested 6 7)],0x10000000b14c65f110000000a1ea2e0410000000b92f81a4100000009c6ba2af10000000915b9b3610000000708427de100000008063f6be10000000684810941000000097bb245e100000007b7ed73d1000000068af2847100000005254907d100000007341b3d31000000041dc744f100000005254907d100000003165f14a100000004a188f0e100000002929ff00100000002929ff0010000000107716801000000057d248c4100000005a8f48af1000000036e3591e1000000036e2cd14100000004a1993bd10000000292ad83d1000000039a0e5131000000018b2bc0f10000000292ad83d100000001077c44a10000000292a45c11000000010774f1a1000000010774f1a1000000000000000,0x1002000000000080080000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,5,7,23,5],⟨[0,1],[]⟩⟩,[(7215,.height 5),(15479,.height 7),(36848,.vote 1 2),(2340,.vote 3 4),(10568,.vote 6 7),(9452,.both 1 2),(6721,.both 3 4),(3114,.successor 4),(8263,.nested 6 7)],0x10000000dfb0c74d10000000ca233906100000014eca93ed10000000f4e8ef3910000000d49f4ce4100000009687821410000000f767288a10000000a36e68fd100000011abc5d7f10000000c187de2310000000cc03e41e100000008105a6d210000000abccbc34100000006738f966100000008105a4ea100000004d6a310810000000741e3f97100000004082f808100000004082f6201000000019ce720010000000daa992ed100000008debfe6110000000986812a110000000560312fd10000000c069ce7f10000000741c8823100000007e988e1e10000000408189d2100000005a5098621000000026b4dc6610000000408187ea1000000019cd4d08100000004081d1281000000019cd87a01000000019cd861a1000000000000000,0x404000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,7],⟨[0,1],[]⟩⟩,[(647,.height 5),(14183,.height 7),(38552,.vote 1 2),(5401,.vote 3 4),(15521,.vote 6 7),(5341,.both 1 2),(4766,.both 3 4),(2361,.successor 4),(4163,.both 5 6),(9067,.nested 6 7)],0x100000009ef50d3b100000008f51637a10000000dc8c06fe10000000add0c6851000000091868260100000006ab9d63c100000009de2b17c1000000073e02b7b10000000b7035301100000008938ccf81000000081222dc5100000005b7adbd51000000080131c5f10000000492f465f100000005b7b39ba1000000036e34456100000005255a837100000002dbd9289100000002dbdf06f10000000124bd6801000000064a16c85100000003cfca7fb1000000052554978100000002dbd4395100000004009ad9f100000001b71ae1f100000002dbda17a10000000124b9756100000002dbdeab810000000124bd1ee10000000124c1d0c1000000000000000,0x200201000,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,9],⟨[0,1],[]⟩⟩,[(1822,.height 5),(1822,.height 6),(6032,.height 7),(35517,.vote 1 2),(17738,.vote 3 4),(5120,.vote 5 6),(31950,.vote 6 7)],0x100000009520e1401000000083d38f001000000083d38f001000000071fb3ad010000000937f66401000000070e4c1c0100000007328b680100000005f976f8010000000700a8e60100000005ebd3c2010000000654153601000000053f40120100000005bcad720100000003fb449e0100000003c723e401000000031a903401000000030a5eb2010000000229aa48010000000205bb1001000000015927600100000002a5a9720100000001d5268a0100000001d5268a01000000016ce5160100000001a105d0010000000138c45c01000000009c622e0100000000684174010000000068417401000000000000000,0x8000000000080102000000582040c081030060000000c0081000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,23,11],⟨[0,1],[]⟩⟩,[(441,.height 5),(441,.height 6),(7313,.height 7),(29456,.vote 1 2),(19688,.vote 3 4),(7965,.vote 5 6),(34696,.vote 6 7)],0x100000008cc15340100000007e19f3b0100000007e19f3b0100000006f50eed8100000008d049dd0100000006fb5deb0100000006fb5deb010000000610e7f20100000006eebff001000000060449f701000000061d85ed0100000005330ff40100000005f7abfc01000000043bfc0001000000042f5e0501000000035e24020100000002b2c3f00100000001d4ebf2010000000273ae090100000001a274060100000000718dd301000000005851dd01000000004bb3e2010000000025d9f10100000000193bf60100000000193bf601000000000000000,0xffc1fffc1ffff0cff9fffc5ff9ffe7ff9fff1bffcfff9fff9fff1bfff3fff3fff9fff1bfff9fffcfffc5fffcfffe7ffc5fffe7fff3ffc5fffe7ffc3fff1fff8410004ff3ff9ffff1f60100c000810000000fffff04010300000000e7ff3ffe7ffe7ffe7fff1f9080c00fffc302030080008001000000201020000002,32⟩,
  ⟨⟨[0,0,1,1,5,7,23,13],⟨[0,1],[]⟩⟩,[(2583,.height 5),(2583,.height 6),(5883,.height 7),(42281,.vote 1 2),(18121,.vote 3 4),(4558,.vote 5 6),(23992,.vote 6 7)],0x10000000a3b35940100000008ff18490100000008ff18490100000007b6a9ea810000000a154cfd01000000079d12670100000007c1019f010000000660f51c0100000007631b89010000000626fe3e0100000006bacb2801000000057eaddd01000000060bb2f001000000042745440100000003dd5ecf0100000003350e6e010000000346da1801000000025d89170100000001f8f123010000000150a0c20100000002991a1d0100000002054d3301000000024f33a80100000001bb66be0100000000ddb35f010000000093ccea010000000093ccea01000000000000000,0x400000210400020080000100040000000006,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,5,7,23,15],⟨[0,1],[]⟩⟩,[(1075,.height 5),(1075,.height 6),(6806,.height 7),(36833,.vote 1 2),(16962,.vote 3 4),(6720,.vote 5 6),(30528,.vote 6 7)],0x10000000920c9c60100000008208e120100000008208e1201000000071b321c81000000091e53e401000000071ddc7c01000000072a92e101000000061da0c801000000070bd15801000000060b95a401000000064918b6010000000548dd020100000005ecd41b010000000429dfc501000000040b1e3c010000000348659a0100000002e1f193010000000200776801000000024829e601000000018571440100000000d74abf0100000000b8893601000000005c449b01000000003d831201000000003d831201000000000000000,0x400000008040800000208102081020040020000080102000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,23,21],⟨[0,1],[]⟩⟩,[(7225,.height 5),(2278,.height 6),(11183,.height 7),(53967,.vote 1 2),(7001,.vote 3 4),(7372,.vote 6 7),(287,.both 1 2),(6730,.both 3 4),(3958,.nested 6 7)],0x10000000f7b564a210000000d427903710000000d89d029110000000b4e020ef10000000ca613fd01000000098518644100000009c23e848100000008132da8010000000f37a643010000000c1ca59ce10000000a90e52aa100000008131ff5c10000000813289a4100000004d84e23c1000000081319a49100000004d8483501000000074459be6100000004098b670100000004098515d1000000019d6af6010000000990afe601000000074464bae100000005b8a448a10000000409948ec100000004098e3d91000000019d72490100000004098515d1000000019d6af601000000019d65e841000000000000000,0x204000001004200,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,23],⟨[0,1],[]⟩⟩,[(79,.height 5),(10357,.height 7),(41267,.vote 1 2),(14621,.vote 3 4),(10626,.vote 5 6),(22913,.vote 6 7),(74,.both 3 4),(63,.nested 6 7)],0x10000000b9515cca10000000a6aaa16c10000000a6b070a610000000940e64cb10000000b8cf478a1000000093c095ca1000000093c5908e10000000813bba4c10000000833320ce10000000706cc0801000000081ebd97c100000006f49d67010000000813c2130100000005c280dc8100000004ac329141000000049e8f988100000002616d0111000000025611780100000002561e5481000000024d0704010000000016990411000000000d885b01000000000b5086f10000000004819081000000000b551ad10000000004853a0100000000048ba841000000000000000,0x10000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,29],⟨[0,1],[]⟩⟩,[(3912,.height 5),(3912,.height 6),(6551,.height 7),(43906,.vote 1 2),(28024,.vote 3 4),(891,.vote 5 6),(12804,.vote 6 7)],0x10000000cdbf342010000000b40ad9d010000000b40ad9d010000000992c094010000000c3a042e01000000090378e40100000009177e61010000000768333f010000000855adec8100000006ba684781000000079a40f78100000005fefb5281000000074f986b0100000004f8e5d1010000000488f9790100000003cd8c840100000003feff350100000002ec5f4081000000023246df010000000176d9ea010000000335b339810000000255da898100000000dfd8b00100000000dfd8b001000000000000000,0x400c0000000000080000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,31],⟨[0,1],[]⟩⟩,[(2806,.height 5),(2806,.height 6),(7272,.height 7),(42218,.vote 1 2),(26058,.vote 3 4),(2944,.vote 5 6),(15897,.vote 6 7)],0x10000000c196b74010000000aa8ce38010000000aa8ce3801000000092acfb1010000000b9d983c0100000008bc5dc40100000008d7ea8001000000074bc088010000000860ae160100000006f010da010000000790a05e0100000006200322010000000741c6d20100000005011bde0100000004b0d41c0100000003e0c6640100000003ebb43e0100000002d0d5b101000000027029280100000001a01b700100000001e1ae8c0100000000a08f840100000000a08f8401000000000000000,0x2000c0000000000004000000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,39],⟨[0,1],[]⟩⟩,[(7371,.height 6),(6006,.height 7),(48767,.vote 1 2),(9214,.vote 3 4),(20982,.vote 4 5),(5027,.both 3 4),(1975,.successor 4),(658,.both 4 5)],0x10000000aaea53801000000093a7f54710000000a4ba964d1000000091d21fb810000000805b543910000000627eacf9100000006b02965d1000000057edd8b41000000084c32cef100000006b3ba4431000000054e80fb81000000041c7fcc2100000006cdb06d6100000004397c2fd100000005a1d35351000000032f88db01000000041c8a717100000001e09d8b41000000032f91ba110000000157aa840100000004388fb92100000001cf1392210000000303f04b110000000134c2f8010000000134ca10e1000000000000000,0x81040004000a182c4410000,7⟩,
  ⟨⟨[0,0,1,1,5,7,23,47],⟨[0,1],[]⟩⟩,[(6486,.height 6),(6486,.height 7),(45944,.vote 1 2),(18528,.vote 3 4),(22556,.vote 4 5)],0x10000000c529f02010000000adf7d3e010000000adf7d3e01000000096c5b7a010000000adf7d3e0100000007f939b60100000007f939b601000000068617f201000000073fa8d40100000005cc87100100000006483cfc0100000004d51b3801000000068617f20100000004d51b380100000004d51b3801000000039fd46a0100000002e6438801000000022cb2a601000000022cb2a601000000017321c401000000022cb2a601000000017321c401000000000000000,0x100000002008000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,5,7,23,55],⟨[0,1],[]⟩⟩,[(47,.height 6),(11688,.height 7),(55115,.vote 1 2),(18127,.vote 3 4),(14979,.vote 6 7),(44,.both 3 4)],0x10000000d15c8ee810000000bc622e9410000000bc716f2610000000a77ee87810000000bc36f01c10000000926781fc100000009273cc96100000007d8145e8100000007d3e847410000000682d09e8100000007ca729d01000000067ab4e8010000000929890f810000000689aee6810000000544621081000000053c465a0100000003f1f22ac100000003eb30680100000002a232bf01000000029ccaf0010000000006bd79e10000000002b07a010000000002b3e781000000000000000,0x402060000,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,63],⟨[0,1],[]⟩⟩,[(6874,.height 6),(6874,.height 7),(50278,.vote 1 2),(26213,.vote 3 4),(5486,.vote 4 5),(4274,.vote 6 7)],0x10000000d0f558e010000000b860032010000000b8600320100000009fcaad6010000000b860032010000000873557a010000000873557a0100000006ea001e0100000007aeaacc01000000062555700100000006ea001e010000000560aac201000000092ac10b0100000006181653010000000560aac201000000048ec0f7010000000312aab801000000024e000a01000000024e000a010000000189555c010000000189555c01000000000000000,0x6000000200800,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,87],⟨[0,1],[]⟩⟩,[(18828,.height 7),(36771,.vote 1 2),(8103,.vote 3 4),(340,.successor 2),(9244,.both 3 4),(8905,.successor 4),(9244,.both 5 6),(8565,.successor 6)],0x10000000f4c9606810000000d4f1431410000000ffce69b810000000d407ae8410000000b174163c100000008df664bc10000000adcea574100000008d5ab18410000000be14ba4010000000c3cbe78810000000771ac64810000000771b2c00100000008e91f904100000004796b4f410000000771b2c001000000035d7342810000000a1859c78100000005a3d8a56100000005a3d8a561000000024b40ea01000000058b8f01c10000000237d2cd810000000237d2cd81000000000000000,0x40800000,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,95],⟨[0,1],[]⟩⟩,[(18557,.height 7),(41389,.vote 1 2),(11477,.vote 3 4),(6946,.wait 1 2 1),(3870,.successor 4),(10816,.both 5 6),(6946,.successor 6)],0x10000000d68b11f010000000c1c7f9e0100000010e9bc0cc10000000c53dcff010000000eacb206810000000a619301010000000e7f3484810000000a6192d4010000000cc4637b810000000a61abd9010000000b0967258100000008a6af830100000007c9302c010000000530cd2a010000000530d7e30100000003e4a2cf0100000008a69ed501000000067cf7148100000003e49483010000000298630201000000029862a801000000000000000,0x11000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,119],⟨[0,1],[]⟩⟩,[(20916,.height 7),(54702,.vote 1 2),(4362,.successor 2),(12191,.both 3 4),(7829,.successor 4)],0x100000011b47e0a710000000ff483b4a10000000ff2e90fe10000000e7e2e79310000000d07ab0a410000000a1ad2f0410000000a1929152100000008a46e7e710000000e79c8fbe10000000d035ceee100000008a01837810000000729ac2a810000000e41d5b35100000007b35535610000000aeacd989100000005434176010000000cf571fb9100000007033c14010000000980163af100000004acd2b80100000002ecd8aa61000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,127],⟨[0,1],[]⟩⟩,[(21184,.height 7),(46901,.vote 1 2),(31915,.vote 3 4)],0x1000000154eb6400100000012f0a2000100000012f0a2000100000010928dc00100000012f0a200010000000e347980010000000e347980010000000bd66540010000000e347980010000000bd66540010000000bd665400100000009785100010000000e3479800100000009785100010000000978510001000000071a3cc0010000000978510001000000071a3cc001000000071a3cc00100000004bc288001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,2],⟨[0,1],[]⟩⟩,[(3120,.height 5),(7678,.height 7),(35838,.vote 1 2),(15774,.vote 3 4),(34470,.vote 6 7),(3120,.wait 6 7 7)],0x100000009d675c801000000089927640100000008859df201000000074cf86801000000093aef900100000006d111bc0100000006ac33b0010000000593c3580100000006ac33b0010000000593c35801000000057744c60100000004743624010000000589c4ac0100000003c1af040100000003c1af040100000002dda43001000000030d66f201000000023a1b120100000001158e8801000000046aad200100000003b826000100000002f6be480100000003059ee001000000025317c001000000025317c00100000001be51d00100000001be51d001000000010bcab001000000010bcab00100000000b287200100000000b2872001000000000000000,0x180081c00000007000810000003800607002008000000010000000,8⟩,
  ⟨⟨[0,0,1,1,5,7,29,3],⟨[0,1],[]⟩⟩,[(3161,.height 5),(7819,.height 7),(37665,.vote 1 2),(17694,.vote 3 4),(30499,.vote 6 7),(3161,.wait 6 7 7)],0x100000009f210190100000008c067d1e100000008ac9ca681000000076eb59c810000000964503e2100000006f008662100000006ca1b76d100000005ad68d54100000006ca1b76d100000005ad68d541000000058ff78ad10000000488ee8d6100000005a46e432100000003d40ed76100000003d40ed76100000002ebdf2181000000031bafb2d100000002447746b1000000011b7fb5c100000003c4a920010000000300b6c581000000030fc96a01000000025ae9b401000000025ae9b40100000001c42f470100000001c42f4701000000010f4f9101000000010f4f910100000000b4dfb60100000000b4dfb601000000000000000,0x80406040c080000c0103000000700607000030000000018000000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,5,7,29,5],⟨[0,1],[]⟩⟩,[(1806,.height 5),(22124,.height 7),(19316,.vote 1 2),(22407,.vote 6 7),(14668,.wait 1 2 1),(6817,.wait 5 6 5),(12863,.nested 6 7)],0x10000000f2e5a44c10000000e255d5ac1000000171bf2eba10000000fc8e01d0100000011bb66cfc10000000c136386c100000014ce908fe10000000d1c5a77e100000014ce908fe10000000d1c5a77e10000001120b901c10000000a59bfe6510000000a59addf010000000847bd32c10000000847bd32c10000000635cc86810000000aeae6fd01000000052ce637b10000000211eb2e010000000dcb509ca10000000847e2b1410000000cc255876100000006e698ede10000000cc255876100000006e698ede10000000aeaf777c1000000052cf3f3510000000423ec5501000000031af13fc1000000031af13fc10000000211f62a81000000068c7307e100000002120031c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,7],⟨[0,1],[]⟩⟩,[(4079,.height 5),(4079,.height 6),(4968,.height 7),(48624,.vote 1 2),(13867,.vote 3 4),(24383,.vote 6 7)],0x10000000b53920a0100000009dc08580100000009dc08580100000008510b66810000000ac56f520100000007d65bee0100000007d65bee01000000065ed23c0100000007d65bee01000000065ed23c01000000065ed23c01000000050e2f0901000000062a7479010000000424c80f010000000424c80f010000000321f1da010000000389edb9810000000287178481000000011c45700100000003dff5a681000000030a01ec01000000030a01ec0100000002478171010000000247817101000000015e1a7701000000015e1a770100000000e966fa0100000000e966fa01000000000000000,0x1002040000060040c000c00000000c000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,29,9],⟨[0,1],[]⟩⟩,[(13615,.height 7),(45901,.vote 1 2),(29704,.vote 6 7),(270,.both 1 2),(145,.successor 4),(3942,.both 5 6),(6423,.nested 6 7)],0x10000000c073f8f510000000a8a0335b10000000a818779a100000008fdea65410000000cfba5778100000009926fdd8100000009389ea52100000007f9b8406100000008cc24dea1000000077b2a2e210000000778b3b7610000000662292a81000000063fdda3c1000000057007c4a100000005038dfe2100000004292fcc4100000003f8e59061000000033116df31000000019b87900100000005bfc36f8100000003f21565810000000419476e01000000032721906100000003272022c1000000025d564281000000016b34dca100000000f220ac41000000016b3815a100000000f22455c1000000000000000,0xc0000200800c00000803000000600000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,11],⟨[0,1],[2]⟩⟩,[(3773,.height 5),(48165,.vote 1 2),(20207,.vote 6 7),(8368,.both 1 2),(3980,.late 2 6),(7753,.late 2 7),(7753,.late 2 8)],0x10000000f89a5eca10000000df135baa100000011494ff4a10000000d36ae2fc100000010253a45c10000000bd779d5010000000eb1168d510000000af9a876010000000eb1168d510000000af9a876010000000bf3e5098100000008aa26ae0100000008aa26ae0100000006ee85580100000006ee8558010000000532e4020100000006e731bdc1000000045513570100000001bba1560100000005c6c5280100000005c6c474010000000455135701000000029972010100000001bba1560100000001bba15601000000000000000,0x1400000000020000,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,11],⟨[0,1,2],[]⟩⟩,[(2957,.height 5),(2957,.height 6),(7454,.height 7),(57569,.vote 1 2),(29062,.vote 6 7)],0x10000000a16da7e510000000a0c5c2b81000000088ec73bc10000000baef3980100000008b2074801000000088de603810000000733912001000000088de603810000000733912001000000070f6fdb8100000005d14e35010000000651f7380100000005281ac70100000005281ac70100000003fe3e56010000000412838b8100000002e8a71a8100000001aa85740100000002dd343201000000023400c40100000001a700930100000000fdcd250100000000a9336e0100000000a9336e01000000000000000,0x6008080800c0040102,7⟩,
  ⟨⟨[0,0,1,1,5,7,29,13],⟨[0,1],[]⟩⟩,[(3781,.height 5),(12039,.height 7),(51148,.vote 1 2),(30007,.vote 6 7),(3025,.nested 6 7)],0x10000000de634ef310000000c2197cb310000000b539258210000000a4b85fc210000000e14c162010000000a8b871a0100000009af699d4100000008dc8ce6c1000000098423bbc100000008aa10b50100000007d529888100000007265b78e10000000785fe8121000000064e02a5410000000622bcc3c100000004dfef6f810000000420a95f0100000003932b72810000000203c9040100000003a98cd14100000002d131dac100000002d130a241000000021ce4eee100000001448c1b4100000000d85d67810000000144869d0100000000d859be01000000000000000,0xc00040100300010200c0030000002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,5,7,29,15],⟨[0,1],[]⟩⟩,[(541,.height 5),(541,.height 6),(6044,.height 7),(21520,.vote 0 1),(45674,.vote 1 2),(2042,.vote 5 6),(23637,.vote 6 7)],0x1000000070372ad410000000637924b410000000632ec71010000000565f3e841000000070e473a01000000057686760100000005670c0f0100000004aaa6140100000005670c0f0100000004aaa61401000000049b2bad0100000003dec5b201000000044b6f1401000000038f091901000000038f09190100000002d2a31e01000000025426bf010000000197c0c4010000000159d72801000000006c58d101000000005cde6a01000000002e6f3501000000001ef4ce01000000001ef4ce01000000000000000,0x80008200080181218180c01c096060600e00001f0243030180382481818018000f04903030030000c0006,8⟩,
  ⟨⟨[0,0,1,1,5,7,29,21],⟨[0,1],[]⟩⟩,[(5086,.height 5),(12356,.height 7),(51605,.vote 1 2),(18138,.vote 3 4),(5546,.vote 6 7),(6039,.nested 6 7),(1231,.slope 5 6)],0x10000000ed26079410000000cdf5b73410000000cdf5b73410000000ace373ec10000000e2ae8c5010000000a44deb90100000009c9d49d610000000851d9b3010000000a3350b44100000008b6a3174100000008020154a100000006b750592100000007cc199641000000054f85b84100000005a5e932c1000000043c6d868100000004b4df44010000000387a773010000000169762e0100000005aa8bb8c1000000047a408d41000000043f8a08c1000000032fa8e621000000021e41bfc10000000169812a81000000021e3145010000000169762e01000000000000000,0x20200002,6⟩,
  ⟨⟨[0,0,1,1,5,7,3],⟨[0],[1]⟩⟩,[(21794,.vote 1 2),(11380,.vote 3 4),(14845,.vote 4 5),(23156,.vote 5 6),(3193,.both 3 4),(5949,.both 4 5),(7152,.nested 5 6),(12531,.late 1 7)],0x10000000b36a971510000000ab339dbc10000000a4732e23100000008e6124eb10000000968157181000000091cc13d9100000007066e219100000005e52a225100000005e7d8d0010000000594a74ab100000004ebd8d1b100000003a8643291000000032bbe6b2100000004604607a10000000275ebd5310000000275e73a410000000133c9f20100000004de2621310000000498eda98100000002d12b5291000000024c7afa0100000001ea5ff4b100000000c42a8721000000024c6e142100000000c425ebc100000000c4223ca1000000000000000,0x80000000204200001000400,6⟩,
  ⟨⟨[0,0,1,1,5,7,5],⟨[0],[1]⟩⟩,[(22386,.vote 1 2),(7456,.vote 3 4),(12644,.vote 4 5),(12551,.vote 5 6),(671,.both 1 2),(5263,.both 3 4),(9805,.both 4 5),(11787,.nested 5 6),(17437,.late 1 7)],0x10000000deaf77f910000000ce347da110000000c1c1c11510000000d3f1645510000000bfbdba5610000000b020a6b510000000843cb769100000008d6eacb110000000793ad9cc100000007ff70970100000006506c9701000000050d1cc6b100000003c9da7ba1000000065064df31000000032833fce100000003283a137100000001434bac010000000831e79551000000079052cb61000000046b61f11100000003c9ca98c100000004358d930100000003282f690100000001e4df98b100000001434323a100000003c9d1d36100000001434451810000000143493061000000000000000,0x112010010,6⟩,
  ⟨⟨[0,0,1,1,5,7,7],⟨[0],[1]⟩⟩,[(21150,.vote 1 2),(11137,.vote 3 4),(22742,.vote 4 5),(21305,.vote 5 6),(2352,.both 3 4),(4383,.both 4 5),(5269,.nested 5 6),(11662,.late 1 7)],0x10000000a9bf3b8810000000a02eb1ec1000000096d78e30100000009000bb3b1000000091a4f5a6100000008dcff750100000006c8468101000000063e86035100000005fafb022100000005bda03e4100000004fbbfe751000000040d79c0f1000000036c2017e100000003e734d1f1000000027df02df1000000027ddb1d01000000016dcf7601000000036311826100000001b18ca02100000001693940510000000090812be100000001b18dfec100000000908a48610000000090796e01000000000000000,0xa0200000064c0800324000200,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,1],⟨[0],[]⟩⟩,[(1863,.height 4),(16365,.height 7),(26498,.vote 1 2),(2545,.vote 4 5),(7970,.vote 5 6),(17190,.vote 6 7),(4827,.both 1 2),(301,.successor 3),(3466,.both 4 5),(8193,.both 5 6),(10781,.nested 6 7)],0x100000011bbb6af610000000ea7bb1fd10000000d8832fa810000000f8ec55ce10000000c48ad23f10000000f77afbb610000000c48b310d10000000e4f4573310000000b092bde710000000b936ca72100000008bcabb5710000000a53eb61a1000000077d29142100000007e7a1ede1000000063d9bca3100000004fe1a5a1100000003be950121000000086d47c811000000060b04655100000008a5590d01000000060b0746b10000000549c58571000000031ecb0651000000031ec7a0d1000000013f84e0010000000b91e857c100000007ea5d0a8100000009f0ef6ce1000000074a99a3f10000000af22d95b1000000074a9f90d1000000095131f33100000006aadace710000000695592721000000045e5aa57100000005f59a51a100000003be9a74210000000429134de1000000031ecf9a3100000001df4e2a11000000013f8b412100000005f4009131000000038bfdcd710000000592902fd1000000038bfeaba100000002d6be2ed1000000013f83f1e1000000013f813a41000000000000000,0x10040000020001000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,5,7,9,2],⟨[0],[1]⟩⟩,[(19206,.vote 1 2),(17231,.vote 4 5),(12158,.vote 5 6),(18668,.vote 6 7),(1052,.both 1 2),(490,.successor 3),(4500,.both 5 6),(8841,.both 6 7),(4831,.late 1 5),(13022,.late 1 8)],0x100000011e14a3bf10000000e8f766fa10000000dbed8a6f10000000d9059fdb10000000be0b12061000000107acc6a210000000caa842e010000000c7c0584c10000000acc5886e1000000093622e631000000078efd1d410000000821c62c21000000067a9c42a100000006d6b9c8a100000005662c7ef10000000451b7b421000000033d4e9861000000088e4b3751000000067f87d4f100000006e09abdc100000005661c700100000003cffafed100000002b30c82e100000002b31116c100000001146bdea1000000089f2527310000000858bd4dd10000000704cbb69100000007ce9ec431000000067aa90c6100000003c7839211000000033d58a6c10000000399762cc100000002b31ed261000000019eaa0791000000011476db210000000406fec541000000033d447b0100000001146af08100000001146e9a01000000000000000,0x200402666041cb9980040201000000010010018004002000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,5,7,9,3],⟨[0],[1]⟩⟩,[(13584,.vote 1 2),(19422,.vote 4 5),(12977,.vote 5 6),(18799,.vote 6 7),(6364,.both 1 2),(209,.successor 3),(5687,.both 6 7),(5896,.late 1 5),(5896,.late 1 6),(11166,.late 1 8)],0x100000014c74c4291000000102b4647610000000fd0bb7211000000129885e2310000000e7f5893e100000012555acb910000000e7f54bb8100000011471f2ba10000000d2df1e7a10000000ca2e2e1510000000939cd42810000000b517c3f6100000007e866aae10000000858dbd66100000006970041a10000000545a1212100000003f43a9e2100000009574785f10000000696e34c610000000a04f50b010000000696ee25b1000000060be63481000000034b802db1000000034b802db100000001516dc161000000093996ab310000000890eaadb10000000890e6d55100000007e83ae221000000049ccd1db100000003f41d66c10000000464929241000000034b6dde3100000001fa0ebdb100000001515f1b6100000003f419f58100000003f41d900100000001515f300100000001515f3001000000000000000,0x1008000000001000200000200000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,5],⟨[0],[1]⟩⟩,[(3285,.vote 1 2),(18379,.vote 4 5),(10753,.vote 5 6),(13163,.vote 6 7),(14915,.both 1 2),(286,.successor 3),(7786,.both 6 7),(8072,.late 1 5),(8072,.late 1 6),(15286,.late 1 8)],0x1000000192f3622a100000011ebb806d1000000121de35d810000001aad7397f100000013d883c9810000001623a495c1000000101dd9f53100000018df995871000000120a115a0100000012ea404a010000000ca0f71141000000111c640e610000000ad2f1cf710000000b6d51be41000000090579d2f1000000073794a8c10000000569b278c10000000e492fa8d10000000882cf3b11000000103194d3b100000009056fe6510000000a308062110000000482ba6e510000000482ba6e5100000001cde628410000001274d1ba310000000bba403421000000118dec8af10000000ad35908c10000000bb2a7a901000000065099a4210000000acbbe81810000000569ae808100000006039f45810000000482ba6e5100000002b4d5442100000001cde628410000000b3d46fe110000000569a690010000000648ff1ce100000001cde2300100000001cde23001000000000000000,0x2200012200000010000000010,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,5,7,9,7],⟨[0],[1]⟩⟩,[(13618,.vote 1 2),(16713,.vote 4 5),(11952,.vote 5 6),(16940,.vote 6 7),(9586,.both 1 2),(226,.successor 3),(6148,.both 6 7),(6374,.late 1 5),(6374,.late 1 6),(12070,.late 1 8)],0x1000000159e986581000000108afd2521000000106f4ea2810000001494760d610000000fabeb9c81000000131e9330b10000000ecb4dbbe10000001327b956610000000e3f2ee5810000000e4f17220100000009f908d6010000000ce25b4fc1000000088c4de8810000000905e35681000000071f97006100000005b2df33810000000446260f810000000ba991faa1000000072ca1ec210000000b96b45721000000071f9b7821000000072f7e5821000000038fcc9e21000000038fcc9e21000000016cb75a810000000942b28541000000088c517b8100000004fc871941000000044627d90100000004bfbd4701000000038fcc9e21000000022314d141000000016cb75a8100000004462b6c01000000016cb92401000000016cb92401000000000000000,0x2000000200000000200000000040,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,9],⟨[0],[1]⟩⟩,[(26377,.vote 2 3),(2393,.vote 6 7),(9602,.both 1 2),(5627,.gap 1 3),(8163,.both 5 6),(13790,.nested 6 7),(9674,.late 1 5),(911,.late 1 6),(23464,.late 1 8)],0x1000000171cd0abf10000000f8e9de5410000000f93bdf44100000015569183410000000e74cb9a71000000161491e0110000000e8e3c8e1100000017ec1f91010000000f8998fdd10000000fb8b4ea910000000a21b1b4c100000011397ab7d10000000a21b6d7a10000000a21b1fde10000000a21b7455100000005ce9805e100000005ce9b8ad10000000fe74f2cd100000009cf51a5a100000010d2bc1e1100000009bafa00510000000b34df85610000000567e01a910000000567e0760100000002298cfc010000000fe757f92100000009cf58af8100000010d2c86f5100000009bb048f210000000b34ea14310000000567e8e6f10000000567e9425100000002299405e10000000b358fcee100000005720bf6610000000b34df85610000000567e01a9100000006abc96ab100000002298cb2e100000002298cfc01000000000000000,0x4c00000900000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,11],⟨[0],[1]⟩⟩,[(5880,.vote 1 2),(26877,.vote 2 3),(10013,.vote 4 5),(4616,.vote 6 7),(6621,.both 1 2),(4919,.gap 1 3),(5086,.both 5 6),(10799,.both 6 7),(6881,.late 1 5),(1421,.late 1 6),(16886,.late 1 8)],0x10000001300f880a10000000d1d62ec510000000d2802866100000010f97201f10000000c4dd09ea10000001082f1ecc10000000bbf7990d100000011d9a941e10000000c4dc4ac710000000bd521c6a100000007b09f8be10000000c58b1b02100000007b095e9c100000007b0a22b2100000007b09930d1000000049d2a5f21000000049d250de10000000bf26cbe4100000007db48d7c10000000c928310f100000007b09fedd100000007cf62d57100000003d84d75e100000003d850bcf10000000189b7e46100000007db46388100000007b09ca6c100000003d84a2ed100000003d84d75e10000000189b5452100000004b2826841000000049d2e73810000000189b946c10000000189bbe601000000000000000,0x4080001024000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,13],⟨[0],[1]⟩⟩,[(4194,.vote 1 2),(19799,.vote 4 5),(13036,.vote 5 6),(6455,.vote 6 7),(13737,.both 1 2),(3166,.both 5 6),(10066,.both 6 7),(7873,.late 1 5),(4475,.late 1 6),(17199,.late 1 8)],0x100000019192e414100000012600ace91000000127ec7200100000018cafca0710000001235764b61000000166492edc100000010b9635eb1000000182e75ef91000000111f423b71000000113eb4a2e10000000b8d7434a100000010712fee610000000a8ef17c810000000ab2c1fea100000008cc6e152100000006a7f143e100000005477284810000000de3d6e75100000008606b94110000000f6cd4dcf100000008cc92af7100000009a6a0d571000000046647fa8100000004663b249100000001c27cf74100000010d03b3ab10000000a8efbbd810000000a487a8d0100000005477a96c1000000046635ab0100000001c27896010000000aa7952db1000000054791fb8100000005e24d160100000001c2896ac100000001c27f2601000000000000000,0x5000508000041000008,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,15],⟨[0],[1]⟩⟩,[(8989,.vote 1 2),(18544,.vote 4 5),(13607,.vote 5 6),(7820,.vote 6 7),(11359,.both 1 2),(4654,.both 5 6),(10289,.both 6 7),(6734,.late 1 5),(1738,.late 1 6),(16267,.late 1 8)],0x100000015970dfbe10000000f9a9476d10000000fafeeb92100000014fa4ecb910000000f5020152100000013e9afc9910000000f2bb7f8d10000001484de51010000000f0d2ba7210000000e680e2a6100000009b4f99c610000000dc4c4d5c10000000907e6e461000000090c8a6b910000000786991c01000000059b25b7a10000000483f4b5a10000000bd446f1d1000000072f97a1110000000c6d1f81910000000786a3d6e100000007bf8dd5a100000003c354217100000003c352de010000000181561da10000000907d330a10000000483e48b8100000003c341d1f10000000181487a610000000483f9c18100000001815396c10000000181529401000000000000000,0x120001214000009020000008,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,5,7,9,21],⟨[0],[1]⟩⟩,[(26399,.vote 1 2),(14140,.vote 4 5),(17024,.vote 5 6),(10978,.vote 6 7),(425,.both 1 2),(423,.successor 3),(6207,.both 5 6),(5292,.both 6 7),(7156,.late 1 7),(11956,.late 1 8)],0x1000000155282473100000011d4ffcaa100000010f121e3f1000000107cd51ec10000000ee5d0b281000000132e4657310000000f6891b3e10000000ef444eeb10000000d5d468a810000000d0221e1c10000000abb0cac910000000b7997b9c10000000932888ca100000006bf0827b10000000541b0efa1000000062ce2eeb100000004a46adee10000000a3100a061000000074cf16d2100000006beec8281000000060048d3b100000005185c739100000003d50eb15100000002471a9fc1000000019392df8100000006b3d663c100000005368a9e5100000005f515ab810000000477cfee21000000023bf3bff1000000017d451fe1000000023be8dbd1000000017d45ae61000000000000000,0x1220000001000008,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,23],⟨[0],[1]⟩⟩,[(25060,.vote 1 2),(13413,.vote 4 5),(16663,.vote 5 6),(11614,.vote 6 7),(593,.successor 3),(5440,.both 5 6),(10688,.both 6 7),(16528,.late 1 8)],0x10000001332548b810000001028816c810000000f5ea8a5810000000eba9042010000000d80433681000000118682fb810000000df9e718810000000d55ceb5010000000c1b85ff810000000b8889880100000009c09dc5010000000a23cc5101000000085be4e40100000005f64c3f0100000004a815b60100000005a91d7f0100000004446d4a01000000090bda5c01000000068667fc010000000680afba01000000054f1f5001000000049c677001000000037b987001000000020bb9fc01000000017b1e38010000000491b4010100000003ea8a3c0100000001f551f301000000014e30da01000000014e288801000000000000000,0x420000000000008,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,29],⟨[0],[1]⟩⟩,[(29460,.vote 1 2),(14730,.vote 4 5),(22954,.vote 5 6),(4955,.vote 6 7),(461,.both 1 2),(6736,.both 5 6),(13473,.late 1 7),(7232,.late 1 8)],0x10000001655ab71e100000012b4fecab100000011b10adda10000001135905b510000000f8745b2810000001484666e610000000fc37178210000000f257936810000000d8b821c010000000d768f09210000000b180802010000000be60c525100000009b2de92010000000729dc7a0100000005a85ea801000000065af3ba0100000004d975e8010000000b034cdb6100000007e02acd210000000745ff3dd1000000067724e5010000000563491751000000040a7b3281000000026cba4001000000019dd180010000000677328a2100000004d96a1201000000019dd2e801000000026ca34621000000019dc44201000000000000000,0x5201640001640004,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,31],⟨[0],[1]⟩⟩,[(30037,.vote 1 2),(14806,.vote 4 5),(23767,.vote 5 6),(6454,.vote 6 7),(6122,.both 5 6),(12244,.late 1 7),(6572,.late 1 8)],0x1000000149b94b65100000011600626510000001066ebb6510000000fae2a63a10000000e5976de710000001387f393610000000f398b43210000000e835b0a410000000d1f36c3210000000c22533e410000000a14de66610000000aeaa43cc100000008d04fbcc100000006827cda2100000005242ee04100000005c67616210000000468281c410000000a14de2881000000073e82e481000000073813107100000005e034eaa1000000050a6f333100000003ac2139510000000234144c0100000001780d880100000004682724c100000001780d0c4100000001780d0c41000000000000000,0x12000261000004c200004,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,39],⟨[0],[1]⟩⟩,[(18304,.vote 1 2),(21915,.vote 4 5),(5940,.both 1 2),(11880,.both 4 5),(5504,.successor 5),(7307,.late 1 7),(23704,.late 1 8),(5446,.slope 6 7)],0x1000000170b2c3541000000136bd360e10000001287b5ac4100000014e7c04a81000000125639c70100000013995da4610000000fadee8101000000111ab9f4810000000fade1d5410000000ca2a77c0100000009c8e4a3010000000aff993b31000000085c06e0010000000ca28e82410000000b35b0bf4100000006ef108101000000058232be010000000e41120f8100000009fa602a810000000b67369a8100000009fa5a290100000005b3a5a1010000000446c08b0100000007206a6a4100000002d9ca2c0100000009807508810000000720581ac1000000044699490100000002d9bb860100000002d9be2901000000000000000,0x5400000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,47],⟨[0],[1]⟩⟩,[(19764,.vote 1 2),(15996,.vote 4 5),(10613,.gap 1 3),(12701,.both 4 5),(5884,.successor 5),(11747,.late 1 7),(21407,.late 1 8),(1888,.slope 6 7)],0x100000019f9b682810000001317e87ec10000001290a03681000000149893131100000010e97b5ca1000000194d19e54100000012cdf991d100000014683573f100000010c32565310000000d85d2aae10000000a242834610000000d4330003100000009cead8e510000000e89ad5e210000000d2fd2b8b100000007c461e1010000000717764d0100000012b79632410000000bfb6b7a410000000de33592b10000000aaabc6a6100000006f1a03191000000049254d621000000079e77e361000000030c337201000000079e77e361000000030c337201000000030c2c7721000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,9,55],⟨[0],[1]⟩⟩,[(44611,.vote 1 2),(29557,.vote 4 5),(11507,.late 1 7),(13385,.late 1 8),(939,.slope 6 7)],0x10000001302776e0100000011fa89b18100000010b0feb801000000103a4cfa010000000ed637c0010000000ffef41b010000000de8d444010000000d36c9a7010000000bd2b46d010000000de8d444010000000bcae3b1810000000b20a9d00100000009191c71010000000bcae3b18100000009191c710100000008ec560a0100000006b14087810000000b20a9d00100000008587f5c0100000008587f5c0100000006f46a2201000000059054e801000000042c3fae01000000042c3fae0100000002c82a7401000000042c3fae0100000002c82a7401000000000000000,0x402000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,5,7,9,63],⟨[0],[1]⟩⟩,[(32564,.vote 1 2),(35709,.vote 4 5),(5882,.gap 1 3),(12288,.late 1 7),(13134,.late 1 8),(423,.slope 6 7)],0x100000013da4603010000001063adccc10000000fbb67a00100000012116f54010000000d9e6c6a0100000011fadb4c810000000e34a57201000000102d809c010000000c13263a810000000ec51d7ea10000000ad428da010000000d23bf6281000000096442b9010000000ad428da01000000096442b9010000000882d38a8100000006fc115c810000000cade344010000000885fcde010000000a2ab38101000000071a52b90100000006ff3ab0010000000442fe6f010000000442fe6f0100000002d7544a0100000002d7544a01000000000000000,0x2000000000000000000000400,7⟩,
  ⟨⟨[0,0,1,1,5,7,9,73],⟨[0],[1]⟩⟩,[(8726,.vote 5 6),(1482,.both 1 2),(796,.successor 3),(21652,.both 5 6),(23244,.late 1 5),(44100,.late 1 8)],0x100000030215b55410000002bd980f8c100000028a23bbee1000000286e27c0e10000002180d4c6e10000002d883dcac1000000260922702100000025d50e72210000001ee7bfb3e10000001c4ec320c1000000171cc654c100000019b5ae0dc10000001483b57d81000000171ccecc41000000146cfeef410000000cb8be3c410000000a1fb5dc810000002a22c6a6a1000000251b3feae10000002266bec8e10000001e5f2e48c100000016d85d20c100000012d0c6e2a100000012d0d1780100000009db6c1801000000166b88650100000011856cf2a1000000115158f4a10000000cfd0a1ea100000007caf878810000000531ffd0810000000532084801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,9,75],⟨[0],[1]⟩⟩,[(818,.successor 3),(7687,.gap 4 6),(22260,.both 5 6),(16209,.late 1 5),(53026,.late 1 8)],0x1000000323532ed010000002e704131810000002af30fe6a100000029ff91c841000000234da3a1e10000002f8984e78100000028476112e10000002753e2f48100000020a1f3ffe10000001d98ae8481000000189eedc7c10000001aecfee28100000015f33d5781000000189eec2b4100000015f33bbb010000000df02f65410000000b447d58810000003394f11361000000287f5269610000002c65a7d57100000021cd49acc10000001db909ce61000000157de5e6a1000000157de3e3010000000bda2c0c0100000012541515610000000d5a5baba1000000055758ac810000000557571001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,9,77],⟨[0],[1]⟩⟩,[(7560,.vote 5 6),(1501,.both 1 2),(806,.successor 3),(21929,.both 5 6),(23541,.late 1 5),(44664,.late 1 8)],0x100000030bedd88e10000002c69011e7100000029273474e100000028f278896100000021ee7913110000002e1d507fc10000002685a905710000002650ed19f10000001f4cef3d510000001cab6ab2c100000017686c23f10000001a09e0dd0100000014c6e3e7e100000017686f575100000014afda74110000000ce2619b510000000a40dc92a10000002cc8a8a8510000002857ab5fc100000022d76113a10000001ec29a84f100000017232d8f91000000130e62d941000000130e66d98100000009fbb1d001000000118a0932110000000d278d2ac100000007e47eca71000000054303aaa1000000054306de01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,9,79],⟨[0],[1]⟩⟩,[(826,.successor 3),(6816,.gap 4 6),(22470,.both 5 6),(17305,.late 1 5),(52582,.late 1 8)],0x100000032934547810000002ec53895110000002b3fa026b10000002a49d790610000002387c2f2910000002fe10e7ac1000000288d6caf110000002797a418c100000020d592d0110000001dc50d6dc100000018bf4bb4a10000001b12dd4b41000000160d1ee74100000018bf43b8e1000000160d16eb810000000df6c726e10000000b44a103c1000000379a23ee810000002cb3f389c10000002c6165ebe100000021cdd711a10000001da244d851000000156e43db31000000156e39e0810000000bc0c424010000000d7a9361b100000005643ef1c1000000056436f601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,9,93],⟨[0],[1]⟩⟩,[(1824,.wait 1 2 1),(997,.successor 3),(27139,.both 5 6),(7382,.late 1 6),(62658,.late 1 8)],0x10000003853c472b1000000333d518db10000002feec665b100000030c94e1db1000000289fd45c2100000034bbcc02c10000002c56c8b6510000002d31506e510000002507d16d510000002bbb41f3e10000002391c8325100000027a68e08510000001f1a22cc01000000184cebd34100000014b4de6591000000133edfa9710000000f2a29bce1000000382b64fa7100000030262102e10000002d7e5efd7100000025eb413f510000002268fa40710000001bb574fc110000001501fab2010000000e0151cc010000000c3e30c67100000008297230e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,9,95],⟨[0],[1]⟩⟩,[(1030,.successor 3),(28014,.both 5 6),(6950,.late 1 6),(64007,.late 1 8)],0x1000000391eabd0e100000034a107f90100000031131b47e100000031131b47e10000002942738641000000357bf5f9510000002d706c8cf10000002d706c8cf1000000259fcbe7f10000002bee8a31c1000000241de2702100000027cb3132410000001f9adf570100000018b580e5810000001512e780710000001390efcf610000000f6dac25c10000003cb1f205710000003178fcc0c100000031bb2ff9e100000026a4504721000000270ee78e910000001c3a3b14f10000001575c3cf010000000e4e828a0100000008467986c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,9,111],⟨[0],[1]⟩⟩,[(23515,.gap 4 6),(14727,.late 1 5),(61758,.late 1 8)],0x100000037aae38a01000000367911b02100000032847dc6010000002f1ea2ab0100000029f83ce7010000003445011c010000002eae7a82810000002bb8c03d01000000262239a3810000001e0620ed0100000018dfbb29010000001aa03e7f010000001509b7e58100000024d1d723010000001fff36af0100000013b95565010000000f73314c010000003b96971561000000314e083c010000002fbe37f0810000002621025c010000001b9ba4680100000014b4bb4e010000001bf08eb0010000000dcdd23401000000088c398c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,5,7,9,127],⟨[0],[1]⟩⟩,[(27669,.vote 5 6),(7658,.successor 0),(7658,.gap 4 6),(57015,.late 1 8)],0x1000000340a82030100000033c8c574610000002e44a9e3010000002f8d4f3001000000289c4f1401000000309439d4010000002a76be28010000002a0931b901000000241787d301000000272946f2810000001fd0524a0100000021f3c9a8010000001bfc87df810000001f49ff1501000000197cd9540100000016eb8eba01000000116771430100000029d37b3c0100000022dae6b201000000226d5a43010000001ba0977f01000000197cd95401000000131da2ff0100000014d3d4bb010000000cbe6caa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,1],⟨[0],[]⟩⟩,[(14917,.height 7),(16384,.vote 1 2),(14156,.vote 4 5),(9792,.vote 5 6),(17830,.vote 6 7),(3775,.both 1 2),(303,.successor 3),(4429,.both 4 5),(8252,.both 5 6),(10163,.nested 6 7)],0x100000010123d24b10000000da61ba6310000000cc0a1a5a10000000e6be58ae10000000bb09a50e10000000e262ffab10000000bb0ac6be10000000d308e91410000000aa0a1446100000009bb01c1f100000007705d6ca1000000088850493100000006605cbaa100000006baf9d6f100000005504261e100000004402efd81000000033026a601000000055049f341000000055051abf100000002a823f84100000002a81a6961000000011006ac010000000a7881a2e100000007708049a1000000091bc42ee100000006e87c4ae100000009cde2cb2100000006e88e65e10000000868708b410000000660869461000000057ae711f100000003b84612a100000004d038ef31000000033048b6a1000000038ae5d2f100000002a831b3e100000001981e4f810000000110194e01000000033035d4e100000003303aaa610000000110161aa100000001100e7521000000000000000,0x4400000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,2],⟨[0],[1]⟩⟩,[(15139,.vote 4 5),(11917,.vote 5 6),(18120,.vote 6 7),(437,.successor 3),(6379,.both 4 5),(11885,.both 5 6),(14637,.nested 6 7),(21485,.late 1 8)],0x1000000134b8cf60100000014f711e8e1000000137e71570100000010e5c571f100000010d660bcb10000001146a52a6100000011f6831fa10000000ef9df04510000000f4e75d5c10000000be48e62110000000ab6f742510000000a2aaab071000000092f12fc4100000009b1afa45100000007a7342a21000000061f642dd100000004978688a10000000938d43dc100000007a746aad100000003d3a4a5c100000003d39a9f510000000187d880010000000c8beb28e10000000bd736d70100000009f3127cb10000000b1334dfa1000000092f13d5c1000000055b8182510000000497897c41000000051a26245100000003d396ea21000000024bc6edd10000000187d588a100000005b7c981710000000497933be10000000187de6b010000000187d665e1000000000000000,0x400000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,3],⟨[0],[1]⟩⟩,[(15659,.vote 4 5),(11549,.vote 5 6),(16195,.vote 6 7),(405,.successor 3),(4212,.both 4 5),(11014,.both 5 6),(14824,.nested 6 7),(3399,.late 1 5),(22744,.late 1 8)],0x100000016e7bae841000000178ebea65100000016aa41b2f100000013f90afe8100000013718ed85100000014ae9df90100000014e4f9805100000011d71aad4100000011ac4a18d10000000df83d62010000000c647ed2210000000c04a64cc10000000a9f3d85c10000000b3650ab4100000008da0277d10000000714d105e1000000054f969fc10000000ad70df02100000008da2177c1000000046d0b67d1000000046d01b82100000001c52fa0010000000dd8297f810000000b820e74e10000000cf575a9c10000000a9f5e12410000000632582221000000054faea5c100000005e6c1cb41000000046d0b67d100000002a7d9f5e100000001c5375fc100000006c333daa1000000054fb7f30100000001c53fe64100000001c5382681000000000000000,0x10800000,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,5],⟨[0],[1]⟩⟩,[(8362,.vote 1 2),(18421,.vote 4 5),(12331,.vote 5 6),(14211,.vote 6 7),(12793,.both 1 2),(245,.successor 3),(6678,.both 6 7),(6924,.late 1 5),(6924,.late 1 6),(13111,.late 1 8)],0x1000000161b6ec3d10000001069f167d10000001094f50ec1000000172dcf25d10000001105eb6ac1000000138abe7f610000000eddc6fc5100000015810028f10000000f79e0b04100000010394aaf810000000ad53563010000000e9123eb6100000009491e74c100000009cd2138c100000007bcefbb910000000630b1234100000004a48e0141000000074cf19cf100000007bcf5d93100000003de79653100000003de796531000000018c2f55c10000000fd49547a10000000a0f1668e10000000eeb8ce63100000009492359410000000a088d5881000000056a8fb6e100000009267e3f4100000004a4907381000000052893378100000003de79653100000002523acce1000000018c2f55c100000004a4955801000000018c31c801000000018c31c801000000000000000,0x820000104000000080000000010,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,5,7,11,7],⟨[0],[1]⟩⟩,[(23535,.vote 1 2),(20168,.vote 4 5),(12780,.vote 5 6),(13851,.vote 6 7),(2592,.both 1 2),(196,.successor 3),(5336,.both 6 7),(5532,.late 1 5),(5532,.late 1 6),(10476,.late 1 8)],0x10000001464d18f81000000103b38f4010000000f7345b781000000106ef606c10000000d9a09130100000012b6e644c10000000e36c1bd010000000f1664b9810000000c5d83a9010000000b0b72248100000008a7d9940100000009b87a3c01000000076b514b0100000007d4d12f01000000062ec28c4100000004f2353d0100000003b5aa15010000000769b26f41000000062ebb5ec100000003175f7ac100000003175f7ac1000000013c8e0701000000080989f381000000076b4b8d010000000453e87b8100000003b5a73601000000041f271a0100000003175f7ac100000001dad22b81000000013c8e070100000003b5a17801000000013c8b2801000000013c8b2801000000000000000,0x10400000080020008000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,9],⟨[0],[1]⟩⟩,[(22423,.vote 2 3),(9081,.vote 4 5),(9309,.vote 6 7),(7880,.both 1 2),(4431,.gap 1 3),(7385,.both 5 6),(11817,.nested 6 7),(7928,.late 1 5),(19745,.late 1 8)],0x100000014a4a94a810000000ed29f2b210000000ed50d70010000001300a1af510000000ded611e5100000013a91204010000000e031ae9110000001480f1a8f10000000e2d3185d10000000d648a946100000008dc5a10b10000000e283bab1100000008dc4788f100000008dc5d081100000008dc4b3e21000000055104c2110000000550fdc82100000008e5d5d2f100000008dc30a591000000046e1852c1000000046e1c080100000001c5a4d0010000000d7080110100000008e5e52b110000000e4d318ed100000008dc43d3b100000008d74d3b11000000046e2b80f1000000046e2f362100000001c5b428210000000555bb17f10000000550e8814100000001c5a1d8a100000001c5a4d001000000000000000,0x44000010000000000000,7⟩,
  ⟨⟨[0,0,1,1,5,7,11,11],⟨[0],[1]⟩⟩,[(11166,.vote 1 2),(20128,.vote 2 3),(8041,.vote 4 5),(6977,.vote 6 7),(2300,.gap 1 3),(6106,.both 4 5),(11376,.both 5 6),(13676,.nested 6 7),(20230,.late 1 8)],0x100000011ef58dc610000000e33cbfa210000000d69c6f8610000000d5f34e7e10000000b9a65dba1000000106b354f010000000df456fbb10000000d8fc977910000000bb87780810000000904551421000000075333324100000008cc751c310000000753431251000000075331344100000007534094d1000000046519e601000000046522380100000008d3a61ea100000007534dba7100000003a99f9f5100000003a99d21d1000000017705dc0100000008d3bf14a1000000075362877100000003a9b46c5100000003a9b1eed10000000177168001000000057916818100000004653852c100000001771370410000000177117241000000000000000,0x4800000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,13],⟨[0],[1]⟩⟩,[(31467,.vote 1 2),(15261,.vote 4 5),(9366,.vote 5 6),(7752,.vote 6 7),(3619,.both 5 6),(9030,.both 6 7),(6341,.late 1 5),(2456,.late 1 6),(14707,.late 1 8)],0x1000000165f46a9410000001255889b41000000111e5dc9410000001059ba7b610000000e858590b100000014210d7b6100000010ccaf5aa10000000f6527c4910000000e2c3aeaa10000000b18d19b6100000009356441d10000000a5cbdd3810000000880ecb161000000088f8051a100000007161c7121000000055018b0f10000000440743621000000090132ef110000000716272e61000000038b10e3c1000000038b10f431000000016ad16bc10000000962f28c610000000880f53ba10000000566e0da610000000440786e21000000038b10e3c1000000016ad15ea10000000440811fc1000000016ad5b0e1000000016ad5be01000000000000000,0x2100108000000008,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,15],⟨[0],[1]⟩⟩,[(26994,.vote 1 2),(18092,.vote 4 5),(10123,.vote 5 6),(5382,.vote 6 7),(1746,.both 4 5),(6781,.both 5 6),(11126,.both 6 7),(3787,.late 1 5),(15969,.late 1 8)],0x100000013070168410000000fa21b1fc10000000e9c8ee0410000000dde1137810000000c7cefe0110000001209d749f10000000ebd541c010000000d514cf8210000000c8f72b141000000096c46d64100000007e748d07100000008df8296e1000000079791e7610000000775132a010000000653a05801000000049593681100000003cbc1d26100000007dfa66a810000000653bc9b310000000329d915a10000000329d1b2410000000143e94dc10000000797ae6ca100000003cbd5fe210000000329d915a10000000143ef36e100000003cbe0c8010000000143f790610000000143f1a741000000000000000,0x94400862000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,21],⟨[0],[1]⟩⟩,[(24373,.vote 1 2),(24906,.vote 4 5),(18388,.vote 5 6),(14504,.vote 6 7),(158,.successor 3),(4299,.both 5 6),(8757,.late 1 7),(4615,.late 1 8)],0x10000000ed12b8ec10000000c777cd2410000000bcafa32c10000000bb8e5a2e10000000a50ebccb10000000db6fbc1610000000ac2df4d610000000a8ca19dc10000000948d1136100000008b2b446e10000000738a5e0d100000007988529c100000006308b7fa100000004a46939f1000000039c4f30e100000004205ff4f1000000031845ebe100000005164719c10000000420494bb100000002942dead1000000018c1bcf010000000108128a0100000004926a1ee1000000039c64fdd100000003fc4446c1000000031853e1a1000000018c319bf1000000010820d7e100000001081231e1000000000000000,0x1000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,5,7,11,23],⟨[0],[1]⟩⟩,[(21460,.vote 1 2),(27749,.vote 4 5),(18807,.vote 5 6),(12715,.vote 6 7),(260,.successor 3),(3874,.both 5 6),(3204,.both 6 7),(4569,.late 1 7),(7362,.late 1 8)],0x10000000d88e57c810000000b65d628610000000acf5262810000000ab84a9801000000097aae53210000000c767e338100000009daac498100000009881b4b81000000088606854100000007feb77e0100000006b0d03de100000006ec49618100000005bc25064100000004357b6721000000034789950100000003d9788a2100000002e4c9e8c1000000049c2f51c100000003be88af610000000263b41031000000016b9f1d4100000000fb65d2810000000340ebdd2100000002c9f38ec10000000164f9fbe100000000edfe43c100000000edf70741000000000000000,0x1000000000000004800000000000000000001000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,29],⟨[0],[1]⟩⟩,[(23989,.vote 1 2),(26704,.vote 4 5),(19359,.vote 5 6),(10859,.vote 6 7),(4686,.both 5 6),(9372,.late 1 7),(5031,.late 1 8)],0x10000000fcdd21b810000000d545abc610000000c95aca9810000000c81f76ec10000000b03748de10000000ef2f05cc10000000bbacaeac10000000b7fab3a810000000a1eb831c10000000949d1fcc100000007b799e121000000084785c88100000006bf284a4100000004fbaf596100000003ef8887c1000000046bbf3461000000035f9862c1000000058b92c581000000047f6bf3e100000002cfa61ef100000001afd06f01000000011fe04a010000000457f4c581000000035f876c41000000011fd7cec1000000011fd7cec1000000000000000,0x10000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,31],⟨[0],[1]⟩⟩,[(23897,.vote 1 2),(27349,.vote 4 5),(19882,.vote 5 6),(10993,.vote 6 7),(4389,.both 5 6),(8778,.late 1 7),(4712,.late 1 8)],0x10000000ecd597b410000000c7c09d4810000000bc9720f410000000bb6fc99210000000a50b914510000000e005826a10000000afc70baa10000000ac5105841000000097a7d04a100000008b3152d21000000073a5c323100000007c128ec410000000651aaac6100000004aacf081100000003afa80c210000000423ff50110000000328d85421000000053195c64100000004366eca5100000002a2071d2100000001946f2801000000010d9f70010000000328cc5c61000000010d997421000000010d997421000000000000000,0x80000000224000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,39],⟨[0],[1]⟩⟩,[(6744,.vote 1 2),(32643,.vote 4 5),(6336,.both 1 2),(12672,.both 4 5),(5871,.successor 5),(10948,.late 1 7),(22130,.late 1 8),(2656,.slope 6 7)],0x100000018b4a2540100000014b709f7c100000013c3b87001000000185c99880100000014c73d0f010000001548eaa80100000010b94d520100000014c7312a0100000010b9554a010000000f3d5edc010000000c32f8d7010000000cae7ee40100000009a418df010000000f3d4a52810000000cf0cfe701000000092560170100000006dc063c810000000aa47716010000000aa479f501000000048fa26f010000000799f3ea81000000030a5eb2010000000a22b47401000000079a063a01000000048fa40401000000030a6d5801000000030a647001000000000000000,0x60882000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,47],⟨[0],[1]⟩⟩,[(9444,.vote 1 2),(28048,.vote 4 5),(6431,.both 1 2),(12862,.both 4 5),(5959,.successor 5),(10126,.late 1 7),(23448,.late 1 8),(3682,.slope 6 7)],0x1000000191377ff9100000015068e3601000000140f969971000000191376a9010000001516feac61000000159a9eb3d100000010f97f54410000001516f313f100000010f986e9d10000000fd137e9e10000000cc1bb57410000000cb02718e1000000099a14cbe1000000111a4c6af10000000cdbf3c72100000009c5e49e8100000006afd251810000000acd50c9e10000000acd53674100000004a12457c100000007b721fa7100000003160afa0100000007b73449f1000000031619a00100000003161034c1000000000000000,0x40500000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,55],⟨[0],[1]⟩⟩,[(43658,.vote 1 2),(30977,.vote 4 5),(9221,.late 1 7),(13837,.late 1 8),(2308,.slope 6 7)],0x10000001209dcda0100000010a76e45410000000f762b0401000000106d8db4410000000dbe5f20010000000f762b04010000000ce2792e010000000dbe5f20010000000af3b3cd810000000ce2289d010000000a4e76c7010000000abc9f76010000000828eda0010000000a4e76c7010000000828eda00100000007bac4f10100000005cc27d90100000007bb15820100000006713c970100000003dd8ac10100000003dd8ac1010000000293b1d60100000003dd8ac1010000000293b1d601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,63],⟨[0],[1]⟩⟩,[(22389,.vote 1 2),(47794,.vote 4 5),(6338,.late 1 7),(17765,.late 1 8),(5713,.slope 6 7)],0x100000012db3b7c010000001168bcc4610000001029a3d701000000112c32a2c10000000e5ddfa5010000001029a3d7010000000d7804df010000000e5ddfa5010000000b72d14e810000000cf8463c010000000a46ae97010000000a46ae9701000000079516f2010000000a46ae9701000000079516f201000000079516f20100000004e37f4d010000000814dce80100000006bc0d6c01000000040a6e7401000000040a6e740100000002b19ef80100000002b1905201000000000000000,0x400000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,11,75],⟨[0],[1]⟩⟩,[(14347,.vote 5 6),(722,.successor 3),(4155,.gap 4 6),(19652,.both 5 6),(16942,.late 1 5),(44182,.late 1 8)],0x10000002c0810880100000028b42dec21000000259f9efba100000024c8a582410000001edf849ce10000002938d6190100000023441764e1000000220cb0f9410000001c83f9eee100000019d5ade28100000015712a8ec100000017277cae0100000013159cc98100000015713306410000001315a541010000000c02d6da4100000009a742e681000000232a3667610000001cf5a974c1000000123d139b21000000123d1e308100000009e01d4401000000102e6bf5610000000bc9e8a1a100000004b7259e8100000004b72e1601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,79],⟨[0],[1]⟩⟩,[(14244,.vote 5 6),(723,.successor 3),(4153,.gap 4 6),(19677,.both 5 6),(16970,.late 1 5),(44231,.late 1 8)],0x10000002c162130c100000028c129190100000025ab9c846100000024d4601a510000001ee95450f10000002945f42dc1000000234f49393100000022178075d10000001c8cff1f3100000019dde8e1210000001577f626b1000000172ed23e41000000131b9f0e610000001577f25991000000131b9b41410000000c068dcf9100000009aa32ea210000002655c805210000001cfe6718b10000001242803b6100000012427b7b0100000009e2eb0a010000000bcdb01d6100000004b8aebf2100000004b8aaf201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,5,7,11,95],⟨[0],[1]⟩⟩,[(8485,.vote 5 6),(1094,.successor 3),(29775,.both 5 6),(60645,.late 1 8)],0x100000031faad97710000002e17e292910000002b144fa6710000002b144fa671000000246c8e7ca10000002e547ace61000000280aa16c31000000278d67ddd10000002162dcdf3100000026704938610000001fc8880e9100000022609de2c10000001c3612e4210000001622990c410000001318e0a871000000117e929e310000000dec16ad610000002d6daf286100000023915c139100000019dfdf97f1000000145533bd010000000d8e227e010000000724f6c861000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,111],⟨[0],[1]⟩⟩,[(29412,.gap 4 6),(5883,.late 1 5),(64706,.late 1 8)],0x100000033ef659501000000336c0cb4210000002fc58747010000002c0bd44e0100000027e1f600010000003051c699010000002c60019f01000000286e355201000000247c7058010000001c44b1c001000000181ad3720100000018a712c40100000014b54dca0100000022d7b262010000001eaddc610100000013108fd4010000000f1ecada010000003186601001000000265952dd0100000015b1c2b2010000001bf0a0ff810000000e7681cc0100000007e3989a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,11,127],⟨[0],[1]⟩⟩,[(42725,.vote 5 6),(6064,.successor 0),(6064,.gap 4 6),(45147,.late 1 8)],0x1000000293557590100000029014b49e100000024a31eb00100000025a75bc80100000020f2704f0100000026778ca801000000219fee5f0100000021492f57010000001c9443de010000001f40b527010000001ae288b6010000001ae288b60100000016845c450100000018c6ab2501000000142eaa040100000012262fd4010000000dc80363010000001b998dbd0100000015e0652c010000000f22ff8301000000107dfba3010000000a17550201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,13],⟨[0],[1]⟩⟩,[(32615,.vote 0 1),(37016,.vote 1 2),(2206,.vote 3 4),(12843,.vote 4 5),(10386,.vote 5 6),(40,.both 1 2),(204,.both 4 5),(380,.both 5 6),(4309,.late 1 7)],0x100000004b546c6c1000000043426cf2100000003fc556b81000000041b96f68100000003a41d8241000000043a70e70100000003438aa70100000003444f924100000002ccd63c0100000002b60c4641000000023f5fbcc10000000248d5ae4100000001d15c940100000001715aee8100000000fb7aae8100000001520721c100000000e26ad781000000002bd9a001000000002595b5810000000012ca9381000000000c86e501000000000c87eb81000000000000000,0x48d91b05380005923646c0301b4c1401403592360480da6040002da604000000c0f8011c3e1f03f000,12⟩,
  ⟨⟨[0,0,1,1,5,7,15,1],⟨[0],[]⟩⟩,[(18389,.height 7),(22043,.vote 1 2),(2165,.vote 4 5),(18697,.vote 6 7),(10172,.both 1 2),(374,.successor 3),(5460,.both 4 5),(10172,.both 5 6),(12528,.nested 6 7)],0x10000001160f73a210000000cb0eb9d610000000c3f871d2100000011a3443f410000000c5f42ff210000000f3fded2010000000a3044bd010000000ed2b60e710000000a3041f4810000000cefde0941000000084c176c010000000a8842fb21000000068ce35661000000084c1f49c1000000068ce9e481000000053d8d51c100000003ee24e1810000000642185f4100000003466b5a01000000034671e821000000014f5e7e010000000ad41ec42100000007020d25210000000bbe1b084100000007919f3a61000000095ab59b01000000059a7a04010000000a3ceb55710000000642267a81000000081466d341000000045dfbf201000000069a2781210000000346771b61000000045e03cfc100000003467da98100000001f72116c1000000014f67e58100000003a35a6da1000000014f5dca01000000014f630881000000000000000,0x600000000140000,5⟩,
  ⟨⟨[0,0,1,1,5,7,15,2],⟨[0],[1]⟩⟩,[(16048,.vote 4 5),(10190,.vote 5 6),(19633,.vote 6 7),(431,.successor 3),(6299,.both 4 5),(11735,.both 5 6),(14452,.nested 6 7),(21213,.late 1 8)],0x1000000130cd0574100000014b2fc38a1000000133f1c4d8100000010aed1e431000000109fabb211000000110eaa86a1000000118afa92410000000ec9558d910000000f1ce0be810000000bbdd93a510000000a941dbcf10000000a09afd7b100000009114b2201000000099243c511000000078e71e091000000060b7c2bb10000000488a1e961000000078e7a957100000003c7345a1100000003c73d18510000000182de16010000000c6336bfa10000000bb0c5df8100000009d2c44f110000000abe132f410000000911686681000000054a146ff10000000488b0e0010000000509a9831100000003c746a991000000024450f4b10000000182e5bd610000000488b72e610000000182e565410000000182ec63e1000000000000000,0x40000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,15,3],⟨[0],[1]⟩⟩,[(13778,.vote 4 5),(7473,.vote 5 6),(15417,.vote 6 7),(505,.successor 3),(7369,.both 4 5),(13729,.both 5 6),(16909,.nested 6 7),(24820,.late 1 8)],0x100000015ed9e112100000016ee579e51000000162d24b29100000013288f2e71000000131b82324100000013712efbd1000000137e99746100000010c9058f2100000010a6bb25e10000000d607597d10000000c08ca9fe10000000b3ab6e4810000000a181068310000000b32faf27100000008d75a15b10000000712c3e511000000054e08392100000008d7492361000000046ba808d1000000046ba68ac100000001c4abca010000000dadd459810000000b7e87be310000000c918f78010000000a9c070e8100000006307bf5d1000000054e08ba8100000005e4f79471000000046bac9cb100000002a7166c1100000001c4b0a521000000054df51f2100000001c4a7704100000001c4a63ea1000000000000000,0x40000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,5,7,15,5],⟨[0],[1]⟩⟩,[(11790,.vote 1 2),(2528,.vote 4 5),(15196,.vote 6 7),(14637,.both 1 2),(319,.successor 3),(8669,.both 5 6),(14125,.nested 6 7),(9306,.late 1 5),(23431,.late 1 8)],0x10000001af82c40f10000001322eae031000000133c307e210000001bc9b4dae1000000137db09da100000017ce44972100000010142d64e10000001772e5295100000010062830a1000000147294ba010000000d2c78003100000010bf5805f10000000a667058310000000d2c743b810000000a666d34410000000851f8dcd1000000063d729aa100000009c8b9d2b100000005333f09e100000005333be60100000002147e5c01000000126d7c3ce10000000bdd3c78f1000000102b2ae75100000009c8ad1ca10000000cbae3fdc100000006eefcec310000000a81dcf1f1000000053334723100000006eef927810000000533314e41000000031ebcf6d1000000021475e2a1000000059fbc79e1000000021480df2100000002147e5c01000000000000000,0x40018000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,7],⟨[0],[1]⟩⟩,[(16208,.vote 4 5),(8259,.vote 5 6),(9619,.vote 6 7),(9175,.both 1 2),(452,.successor 3),(6602,.both 4 5),(12300,.both 5 6),(15149,.nested 6 7),(22236,.late 1 8)],0x10000001638e17b61000000114b4f6051000000114ba7718100000014fbdf3711000000114af0d7e1000000141e2823110000000f3e3051410000001329f857510000000f713445610000000e828dd2010000000af4c0a8610000000c86232571000000094e28b5710000000a0874d62100000007ebb7b591000000065631bd0100000004c0a3790100000007ebaac83100000003f5d3213100000003f5d236d10000000195857a010000000a4c305ec10000000981664ec1000000058b85a94100000004c0baddc10000000547e4682100000003f5ea04910000000260640c01000000019598850100000004c09cbfc1000000019589d3c10000000195891841000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,1,5,7,15,9],⟨[0],[1]⟩⟩,[(11232,.vote 1 2),(15250,.vote 4 5),(5187,.vote 5 6),(7619,.vote 6 7),(8083,.both 1 2),(4545,.gap 1 3),(7576,.both 5 6),(12121,.nested 6 7),(8133,.late 1 5),(20254,.late 1 8)],0x10000001614ede1610000000f7625ee110000000f789f65a10000001427e07af10000000e8af270410000001972e0aae100000011fe941f0100000016c5946e3100000010481ac3610000000dbcea7da10000000916d59d410000000f6446550100000009f5650e610000000916d804410000000916cdf9a10000000574188841000000057411d6810000000916d8b481000000048b6c5a41000000048b6f5b0100000001d15fbe01000000121e29f1010000000ba1c59fc1000000105fd348b10000000ad3fc232100000009f0271b010000000569f5b361000000048b5e9ea100000001d1525a8100000005741a6c0100000001d15d570100000001d15fbe01000000000000000,0x10002410000800000010,7⟩,
  ⟨⟨[0,0,1,1,5,7,15,11],⟨[0],[1]⟩⟩,[(7594,.vote 1 2),(15320,.vote 4 5),(7157,.vote 5 6),(9060,.vote 6 7),(6065,.both 1 2),(2348,.gap 1 3),(6233,.both 4 5),(11613,.both 5 6),(13960,.nested 6 7),(20651,.late 1 8)],0x1000000115ef4d1610000000ca239f8310000000c8e480c210000000ff12d9b910000000bf6cc26b100000013d26841710000000f835c836100000011f10d0f910000000e5d4574810000000aa8ec6e11000000077a38e6510000000ba3149a4100000008ad78f511000000077a30c331000000077a49a2b1000000047c842e91000000047c8f9321000000077a6ab6a100000003bd34353100000003bd2a0941000000017edcb201000000095fd7236100000008f92e6d81000000047c930a0100000003bd21e5b1000000017ed62f21000000047cabe021000000017ee6abc1000000017ede88a1000000000000000,0x1000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,13],⟨[0],[1]⟩⟩,[(12352,.vote 1 2),(16481,.vote 4 5),(7585,.vote 5 6),(4647,.vote 6 7),(12259,.both 1 2),(7354,.both 5 6),(11767,.nested 6 7),(7895,.late 1 5),(19661,.late 1 8)],0x10000001803c5709100000011683040e10000001173e38ad100000016b16fadc100000010f8e0ab110000001735bd578100000010a5db71c100000016ec85e5d1000000108e7978610000000fc53f1f910000000ab12e90d10000000f70e590a100000009fdbc7f810000000a4482228100000008b843c4a1000000062d3de0910000000530c39df100000008d2a325210000000469486ad1000000046951398100000001c3b2c401000000102affd6d10000000a968636c100000009c22f64a1000000054b4513c100000004696875f100000001c3c55ac1000000054b36268100000001c3ba5e4100000001c3c16a01000000000000000,0x802200000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,15,15],⟨[0],[1]⟩⟩,[(11451,.vote 1 2),(19366,.vote 4 5),(9585,.vote 5 6),(6931,.vote 6 7),(10323,.both 1 2),(927,.both 4 5),(7169,.both 5 6),(10784,.nested 6 7),(5842,.late 1 5),(17621,.late 1 8)],0x100000014a4c1f3a10000000f08efb5d10000000f0f5cefe100000013e4d7b1610000000ea6539a3100000014ea8ebee10000000f5529bb2100000013d9b7cf910000000f4855c7410000000d8882fab10000000941d09bd10000000d15e50251000000092b68054100000008d6a8785100000007a4282c01000000056486f3d10000000495b399a100000007a419597100000003d20b718100000003d20ce1710000000187375e01000000092b784f410000000495c1eb4100000003d21dc101000000018744dda10000000495a9b66100000001873830010000000187395661000000000000000,0x240102000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,21],⟨[0],[1]⟩⟩,[(25694,.vote 1 2),(23072,.vote 4 5),(17425,.vote 5 6),(14056,.vote 6 7),(175,.successor 3),(4763,.both 5 6),(9701,.late 1 7),(5113,.late 1 8)],0x1000000106a31a2c10000000dcfa17c810000000d108434c10000000cfc7c12e10000000b6db18eb10000000f1d94a0810000000bd7ee26810000000bafdde2c10000000a49230b6100000009a2cea4e100000007fffbfed1000000086a3768c100000006db6c4da100000005248f29f100000003fffe4ae10000000492466ef1000000036db58fe1000000049248cab100000002db6d205100000001b6da31010000000124917601000000051088cce100000003fffee1d1000000046a3a4bc1000000036db7eba100000001b6dac7f1000000012492a3e1000000012492a3e1000000000000000,0x80,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,5,7,15,23],⟨[0],[1]⟩⟩,[(24696,.vote 1 2),(26029,.vote 4 5),(17998,.vote 5 6),(14237,.vote 6 7),(151,.successor 3),(4109,.both 5 6),(8369,.late 1 7),(4411,.late 1 8)],0x10000000e293b6b410000000bea2ffbc10000000b455079410000000b34087a2100000009dbfeffd10000000d0a45d7810000000a37a2b9810000000a1512bb4100000008df9929a100000008501d882100000006e6cc0eb100000007426f9d4100000005ea660d61000000046fcc3e91000000037366122100000003f1991d9100000002f532f12100000003f19973d10000000276ffdae1000000017a99630100000000fc66420100000003736627b100000002f5334761000000017a99789100000000fc666d2100000000fc666d21000000000000000,0x800000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,29],⟨[0],[1]⟩⟩,[(27094,.vote 1 2),(24519,.vote 4 5),(17260,.vote 5 6),(10138,.vote 6 7),(5152,.both 5 6),(10305,.late 1 7),(5531,.late 1 8)],0x100000011605692010000000ea7d8a7810000000dd631ea010000000dc086f6010000000c1bf51001000000105a0086010000000ccfdbde010000000ca485f6010000000b20747e010000000a36624e01000000087c257401000000091a614e01000000076af9ee01000000057a9419010000000453bd9f0100000004dc55d80100000003b57f5e0100000004f1e60501000000031731438100000001dabac301000000013c7c820100000004c6ad870100000003b5846801000000013c865a01000000013c77b401000000000000000,0x8,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,31],⟨[0],[1]⟩⟩,[(26774,.vote 1 2),(25802,.vote 4 5),(18043,.vote 5 6),(10162,.vote 6 7),(4718,.both 5 6),(9436,.late 1 7),(5065,.late 1 8)],0x10000000fe953ab810000000d6b8ce3a10000000cab92ad810000000c97bafec10000000b169e05e10000000ef91e34010000000bbb5d36010000000b93add8810000000a305465c10000000959fa00c100000007c50559210000000855ecda8100000006cae40a41000000050455d76100000003f65cd9c100000004736cac61000000036573aec100000004874107e100000002d489aef100000001b2bb81010000000121d2560100000003656d08410000000121cf02c10000000121cf02c1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,39],⟨[0],[1]⟩⟩,[(29096,.vote 4 5),(10918,.both 1 2),(14387,.both 4 5),(6665,.successor 5),(14062,.late 1 7),(23491,.late 1 8),(1382,.slope 6 7)],0x10000001f57c63491000000188fb83d4100000017ede26a810000001d5527be710000001796d180f10000001ae80afb0100000013f0e7e3a100000018a1b72fa100000012fc83fec1000000131b87dd310000000e929b89810000000f9855a3010000000b3fd70ab10000001236c15d910000000f25e5b3510000000afde95401000000083e6eff010000000c15122ca1000000052d9836e100000008a1504f910000000373b678010000000b81bf545100000008a1504f91000000052d91b4010000000373b678010000000373bcfae1000000000000000,0x10480000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,15,47],⟨[0],[1]⟩⟩,[(30865,.vote 4 5),(9496,.both 1 2),(14402,.both 4 5),(6672,.successor 5),(14487,.late 1 7),(23105,.late 1 8),(973,.slope 6 7)],0x10000001f36e968d1000000191d773181000000184f70a6010000001cde653e31000000179d19d2a10000001acf203681000000144233dff100000018418d1901000000130192b0310000001306217c910000000efcbb99c10000000f5800a9810000000b5666b8210000001407a6d1310000000f4747a7610000000bd29aca81000000085df9f2810000000c184afdc1000000052ef9474100000008a39c20110000000374a0d80100000008a39c20110000000374a0d8010000000374a8db41000000000000000,0xc1200000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,15,55],⟨[0],[1]⟩⟩,[(38737,.vote 1 2),(26861,.vote 4 5),(6464,.both 1 2),(13969,.late 1 7),(13969,.late 1 8)],0x10000001859ef0f8100000012bbc8a041000000121071c901000000162263c1c100000010a70020010000001582b343810000000f0db4278100000012763c54010000000d4514198100000012763c54010000000d87b01a010000000f14bf22010000000a686014010000000d87b01a010000000a686014010000000a6860140100000007ce480f0100000007ce480f0100000004aef8090100000004aef80901000000031f50060100000004aef80901000000031f500601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,63],⟨[0],[1]⟩⟩,[(39017,.vote 1 2),(25911,.vote 4 5),(6590,.both 1 2),(14241,.late 1 7),(14241,.late 1 8)],0x100000018d34fbf510000001319272861000000126a7b4b810000001690bc5b1100000010fa02200100000015edeb41c10000000f58bc144100000012d245eae10000000d8739b18100000012fca8dbe10000000e0174f4010000000f5fee1ec10000000a9c4154010000000e0174f4010000000a9c4154010000000b2411650100000007f530ff0100000007f530ff0100000004c650990100000004c6509901000000032ee06601000000032ee06601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,79],⟨[0],[1]⟩⟩,[(18175,.vote 5 6),(641,.successor 3),(9457,.gap 4 6),(17451,.both 5 6),(9276,.late 1 5),(45000,.late 1 8)],0x100000027be2f7a4100000024c9bde951000000220d86add1000000214ea524310000001c0f08f4c10000002530e94fe10000001fac450aa10000001ee12809b100000019f7275d810000001795bd5ae100000013af3438d1000000153476f7c100000011974de1a100000013af2ab8f100000011974461c10000000b4f585cf100000009376885e10000001ba62b51d100000011ce95f55100000011ce8a15810000000a0eebb0010000000a77d2d2d1000000042ff2ade1000000042fe92e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,15,95],⟨[0],[1]⟩⟩,[(17930,.vote 5 6),(981,.successor 3),(26703,.both 5 6),(54386,.late 1 8)],0x10000002cd21017710000002955f1e0b100000026a200127100000026a200127100000020aa1714a1000000297045e651000000237857ff51000000237857ff510000001df0b826b100000022789b2d610000001c80b22f910000001ed44b5bc1000000194cab832100000013d9a8fc410000001120403bf10000000fb04417310000000c7c3398610000001fe5b672910000001734518171000000123bfce2010000000c27fdec010000000668434861000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,5,7,15,111],⟨[0],[1]⟩⟩,[(7944,.wait 1 2 1),(16188,.both 4 5),(12685,.gap 4 6),(7499,.successor 5),(2718,.late 1 5),(52966,.late 1 8)],0x10000002be82a8ee10000002832c38b410000002634d924c1000000269f0938a100000022dce7d34100000028628ec26100000022c76fe3e100000023196d6c210000001f6f7e926100000017f77e3921000000143561a6410000001471e26ca100000010c7f865610000001eba0eb6810000001a50769341000000101285df010000000c689f55010000001d9f4422010000000f3e74188100000015dcb856e10000000a29a482010000000753bbc381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,15,127],⟨[0],[1]⟩⟩,[(48427,.vote 1 2),(5460,.successor 0),(5460,.gap 4 6),(40652,.late 1 8)],0x1000000261bef8801000000222d0e8f810000001e3e3bb8010000001eff3de0010000001ac033a60100000024588120010000001b4260d8010000001ae0bef28100000016b750b4010000001873cdc401000000147a89d801000000149492e20100000010a5b8fa01000000164f2c8c01000000122c40900100000010579ddc010000000c68c3f40100000013b2c826010000000da1306c010000000ed99ce4010000000916204801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,21],⟨[0],[1]⟩⟩,[(28379,.vote 1 2),(35166,.vote 3 4),(13021,.vote 5 6),(62,.both 1 2),(906,.both 3 4),(906,.both 5 6),(21560,.late 1 7)],0x100000013832aca6100000011609faa8100000010470094010000001053b9bfa10000000dee737b6100000010ef60b0810000000c51065b010000000bc32c77610000000a0934d8810000000a280cd50100000008c98c59c1000000098a5e96e1000000083e6b01210000000b6412ace100000006be9ef0610000000510f228c100000004a1a4484100000000b98136c1000000008b2158a1000000005379e8e10000000037a6f0410000000037a6f041000000000000000,0x448004440000040,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,1],⟨[0],[]⟩⟩,[(22079,.height 7),(957,.vote 1 2),(15890,.vote 3 4),(25441,.vote 6 7),(3307,.both 1 2),(7184,.both 3 4),(3592,.successor 4),(7184,.both 5 6),(14367,.nested 6 7)],0x100000014188f5dc1000000128f51409100000010f31166c10000001452b903f1000000105ffe20810000000f632c18910000000bc7482a610000000e67736b010000000aeaac5a4100000010c97274e10000000ced87bdc10000000bc2ef81c1000000089e55bda10000000c10d0b44100000006e5080fc1000000089e55bda1000000052bc84a8100000007c1c86e01000000044f365081000000044f36508100000001b948c0010000000b7a239dc100000009314a06c10000000c90f1a3f1000000097adb2081000000084323d2a100000005bec98a61000000085ef4cb0100000005bed21a410000000ac0f3d4e100000007c1ad7dc100000006971541c1000000044f1fdda100000006085214410000000295d22fc1000000044f1fdda100000001b936ca81000000044f36c10100000001b9491a0100000001b9491a01000000000000000,0x20000000000000,4⟩,
  ⟨⟨[0,0,1,1,5,7,23,2],⟨[0],[1]⟩⟩,[(18226,.vote 3 4),(18701,.vote 6 7),(8805,.both 3 4),(4314,.successor 4),(6406,.both 5 6),(15761,.nested 6 7),(2575,.late 1 6),(25212,.late 1 8)],0x10000001764ca64810000001854b5ebf10000001686a0126100000016cac764710000001411beb1810000001109c644610000000f558c61810000000f7c2983a10000000d612606b10000001293fde0a10000000fd831f9b10000000ca3fc56c10000000a90174a410000000ec9ae0101000000087337a3410000000a901d44b100000006566f21410000000981badad10000000548095b3100000005480f55a1000000021cca62010000000dc4c201f10000000d051159610000000b9e95298100000007f0c80a81000000070ac6e0b10000000981d2d3b100000005481d55410000000764e9aa01000000032b3dae410000000548234fb1000000021cda5d4100000005481ebbd1000000021cd6b3c1000000021cdb7c21000000000000000,0x80000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,3],⟨[0],[1]⟩⟩,[(19444,.vote 3 4),(18453,.vote 6 7),(10233,.both 3 4),(4740,.successor 4),(12580,.nested 6 7),(10985,.late 1 6),(23565,.late 1 8)],0x10000001c70d73d210000001bbee27c310000001a64fa66c10000001b01aa68d100000017534496d1000000148cd6428100000012016d6ec1000000128da83de10000000f8cdd4411000000163a5f6511000000126a42e6f10000000f41b9b9010000000c46d56e01000000112fdfd1e100000009d23788a10000000c46d7ba41000000075db342010000000b0c8fa4f100000006236ab70100000006236d034100000002749116010000000f586d83c10000000d81003ed1000000096971a1c1000000082f2a02110000000b0c8fa4f100000006236ab7010000000897e404e100000003aeccd1a100000006236d0341000000027491160100000006236d03410000000274911601000000027492eca1000000000000000,0x4000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,5],⟨[0],[1]⟩⟩,[(8643,.vote 6 7),(16146,.wait 1 2 1),(12393,.both 3 4),(5741,.successor 4),(15235,.nested 6 7),(13303,.late 1 6),(28539,.late 1 8)],0x10000001e680915d1000000177fe247c1000000173df166d100000024e7a29bc10000001aaf8e8f9100000018373aebb1000000114b7c1a310000001bd260026100000012c81ad6c100000020516770b1000000164381e87100000017468341e10000000ed4660d4100000012c83189d10000000bd7f44b510000000ed479823100000008e1fafa210000000d61942af1000000076f14b881000000076f24ef4100000002f942d00100000018ec87d351000000105a9fefd10000001153e6369100000009e94fe05100000015e8fd98b10000000d6178b3b10000000e5abad1e1000000076efdd52100000009e96355410000000475c71361000000076f0e0be100000002f9308081000000076f129fc100000002f9342a0100000002f94122a1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,5,7,23,7],⟨[0],[1]⟩⟩,[(19288,.vote 3 4),(13406,.vote 6 7),(5181,.wait 1 2 1),(10236,.both 3 4),(4742,.successor 4),(12585,.nested 6 7),(10989,.late 1 6),(23574,.late 1 8)],0x10000001b395998510000001802e088a100000016e30e1d810000001c7eae332100000017559aa3a100000014df3df0110000001026c108010000001414a174d10000000f8e6bee8100000017a9309961000000126beeb88100000010876f0ce10000000c47fef9e100000011319b784100000009d33947c10000000c47f30041000000075e66b3810000000b0d8630410000000623fd33010000000623f139610000000274cbae010000000d826beba1000000083008e4810000000b0d8bae81000000062401c6e10000000898d2974100000003af3c14c10000000623f5cd410000000274cf57810000000623f139610000000274cbae010000000274c21981000000000000000,0x4000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,9],⟨[0],[1]⟩⟩,[(30569,.vote 1 2),(19902,.vote 3 4),(24305,.vote 6 7),(8408,.late 1 6),(8408,.late 1 7),(8408,.late 1 8)],0x1000000172daf700100000013c8d97501000000127ae94801000000127ae948010000000f81278401000000145c0558010000000eb8b128010000000ed8c418010000000be70710010000000d27c470010000000a561a58010000000c3736680100000009658c50010000000b46a8600100000007847040010000000693e2380100000005a35430010000000643b2e00100000004b2c6280100000002d1aa180100000001e11c10010000000be70710010000000824cef0010000000844e1e0010000000643b2e0010000000693e2380100000004b2c6280100000002d1aa180100000001e11c100100000001e11c1001000000000000000,0x100000400040000,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,11],⟨[0],[1]⟩⟩,[(30318,.vote 1 2),(27189,.vote 3 4),(20228,.vote 6 7),(7422,.late 1 6),(7422,.late 1 7),(7422,.late 1 8)],0x10000001475d8ac010000001176e5f44100000010501eea0100000010501eea010000000dafb1cd0100000011f8cf9e010000000cfebd82010000000d1b0d8e010000000a81b474010000000b9cd4ec01000000091fcbde010000000ac87c9201000000084b73840100000009f424380100000006a2c2d00100000005ce6a760100000004fa121c010000000587a258010000000425b9c201000000027d090e0100000001a8b0b4010000000730530c010000000587a258010000000425b9c201000000027d090e0100000001a8b0b40100000001a8b0b401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,13],⟨[0],[1]⟩⟩,[(33151,.vote 1 2),(21748,.vote 3 4),(17242,.vote 6 7),(9286,.late 1 6),(9286,.late 1 7),(9286,.late 1 8)],0x100000019994e7c0100000015d9be3b410000001468ef02010000001468ef0201000000111fa17901000000167c48660100000010423c3a010000001065a896010000000d253624010000000e8771bc010000000b6a6ba6010000000d7dc50a010000000a60bef4010000000c74185801000000084d6590010000000743b8de01000000063a0c2c0100000006eb29f80100000005305f7a01000000031d06160100000002135964010000000921efb80100000006eb29f8010000000743b8de0100000005305f7a01000000031d06160100000002135964010000000213596401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,15],⟨[0],[1]⟩⟩,[(34589,.vote 1 2),(23282,.vote 3 4),(17223,.vote 6 7),(8302,.late 1 6),(8302,.late 1 7),(8302,.late 1 8)],0x100000016e2e10c010000001388ff2641000000123f44ba01000000123f44ba010000000f4f1d7501000000141a500e010000000e892e12010000000ea8d97e010000000bc09d14010000000cfd4f4c010000000a34be4e010000000c0fc9a201000000094738a4010000000b2243f801000000076c2d5001000000067ea7a601000000059121fc01000000062f7b180100000004a39c520100000002c890fe0100000001db0b5401000000062f7b180100000004a39c520100000002c890fe0100000001db0b540100000001db0b5401000000000000000,0x10,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,21],⟨[0],[1]⟩⟩,[(10371,.vote 3 4),(8928,.vote 6 7),(15808,.both 1 2),(17170,.both 3 4),(15908,.late 1 6),(15908,.late 1 7),(15908,.late 1 8)],0x100000020b8d9a071000000199a76d801000000192c44dd21000000229f0a2fa100000019506337b100000018d89b47e1000000117f533be100000018d89e7d21000000117f54d6810000002696dc81310000001b5fbb5d310000001ae7bc1401000000117f54fc01000000120fc16bc10000000a62ce39410000001257f7dbe10000000a62ce4c0100000010d8d1ebe100000008e3a85c010000000998301691000000038e4358010000001a24f0cd3100000010d8d1ebe1000000103cf20c0100000008e3a85c010000000998301691000000038e4358010000000998301691000000038e435801000000041eafed41000000000000000,0x8000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,23],⟨[0],[1]⟩⟩,[(24474,.vote 3 4),(1737,.vote 6 7),(13587,.wait 1 2 1),(15928,.both 3 4),(14758,.late 1 6),(14758,.late 1 7),(14758,.late 1 8)],0x10000001d0379705100000016e58f7ac10000001641a47c010000001eca9cd42100000016630d7cc100000015c1a04e410000000f22bad70100000015c18d61410000000f22b160810000002259862d71000000184c263cc10000001767ae45c10000000f229ca2810000000fa8a117810000000889bbb9810000000feb8435010000000889b15a810000000fa0f8f481000000083f261a0100000008e691bec1000000034c75a4010000000fa0f8f481000000083f261a0100000008e691bec1000000034c75a40100000008e691bec1000000034c75a40100000003d2655b01000000000000000,0x80101000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,29],⟨[0],[1]⟩⟩,[(19591,.vote 1 2),(10908,.vote 3 4),(8820,.vote 6 7),(11886,.both 1 2),(12910,.both 3 4),(11962,.late 1 6),(11962,.late 1 7),(11962,.late 1 8)],0x100000018d1462be10000001376fce8610000001324199a610000001a3eaf8041000000133f19ad5100000012e5331a610000000d5e863ce100000012e51093a10000000d5e74f9810000001ced3c0b9100000014445c6901000000143b2c78c10000000d5e5b0c010000000dcaff6041000000080576cac10000000d8317d1e1000000080569d4010000000c86c035e100000006af2d8601000000071bb7ecc100000002ac789c010000000c35c2a4c100000006af2d860100000002ac789c0100000002ac789c01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,5,7,23,31],⟨[0],[1]⟩⟩,[(24143,.vote 1 2),(19143,.vote 3 4),(11109,.both 1 2),(12066,.both 3 4),(11180,.late 1 6),(11180,.late 1 7),(11180,.late 1 8)],0x100000015f213a96100000010f15e513100000010a3e66e6100000017479a197100000010bd22fd3100000010691d83410000000b3eebbb010000001068fdb2410000000b3edbd28100000019ccd0fba1000000120554b70100000011a8bb4c210000000b3ec2e4010000000ba44d51c1000000063f5c4b410000000bb51ca321000000063f4fd4010000000bb51ca321000000063f4fd40100000006a4c15341000000027fb98801000000063f4fd401000000027fb98801000000027fb98801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,39],⟨[0],[1]⟩⟩,[(16651,.vote 1 2),(11254,.vote 3 4),(6864,.vote 6 7),(8122,.both 1 2),(14020,.both 3 4),(6495,.successor 4),(21545,.late 1 7),(15050,.late 1 8)],0x10000001ad32387d100000016ab2c10c100000015dda0c2410000001fd389daa1000000193ad7098100000014735622010000000f2344638100000014f01612f10000000f234850810000001942bdd6610000001280750521000000111628ac410000000bc616720100000014cdaa8b610000000cbf5a30410000001049dde9c1000000098f7d9e010000000b36999bc1000000050bc07a010000000868f41121000000035d2afc010000000bc62b1981000000050bc75c810000000868f41121000000035d2afc01000000035d31de81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,47],⟨[0],[1]⟩⟩,[(35323,.vote 1 2),(25782,.vote 3 4),(2884,.vote 6 7),(6766,.both 1 2),(14622,.late 1 7),(14622,.late 1 8)],0x10000001a3ed914510000001546d018010000001493757fe1000000181ad143e100000012f143220100000017459df241000000108359acc100000013c12c7de10000000ea55ede0100000011f6ff46c10000000d12b5d001000000101bb95ac10000000b376fe4010000000fac95ae010000000b89f2f0010000000b376fe40100000008a776340100000006895ae80100000004e7042e0100000004e7042e010000000344ad740100000004e7042e010000000344ad7401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,55],⟨[0],[1]⟩⟩,[(22399,.vote 1 2),(4986,.vote 3 4),(24205,.both 3 4),(24205,.late 1 7),(24205,.late 1 8)],0x100000023abe51c9100000021d1acdd010000001f83ade651000000217d7f69110000001d67de060100000019b4dbe931000000144bd67b3100000015dfdb6ed100000011ca3a0bc10000002591029bb10000001e40dd8fe10000001771c232010000001208bcc4010000001989fe1c610000000dec5a222100000018f14b45b10000000d868d930100000012a16f9ab1000000081d8825010000000e05cd45e10000000569056e010000000e05cd45e10000000569056e0100000005ced1fd21000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,63],⟨[0],[1]⟩⟩,[(44106,.vote 1 2),(8525,.both 1 2),(10524,.both 3 4),(18423,.late 1 7),(18423,.late 1 8)],0x10000001c7bc958510000001808570971000000173c7fa8010000001dd6b6743100000016ea34444100000016c1b52fa10000001097d7f561000000156e002f310000000f80d8a9010000001be8ce4b41000000149dbb62a100000013e3bd2b210000000db9e88c010000001309dff5810000000c3bad308100000010ac194bc10000000a4b6e69010000000b6467fce1000000062d423f0100000008b3b52c81000000041e2c2a01000000041e2c2a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,87],⟨[0],[1]⟩⟩,[(20809,.both 3 4),(9640,.successor 4),(16811,.wait 5 6 5),(3951,.late 1 6),(48789,.late 1 8)],0x100000029652b515100000026cdedf071000000243f77be4100000027291c185100000020ea1301610000001d43d880b100000019128315910000001b91a23e3100000016eda2638100000024a9ef6a710000001e6ae9b4d1000000191278f1a1000000146e7c784100000016ed9c60e10000000cf12d43a1000000146e7675a10000000a720e1b010000001f56479cd100000013df763b1100000013df6eb7c10000000ae7ba9e010000000c7b9267d100000004fe3d914100000004fe378ea1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,95],⟨[0],[1]⟩⟩,[(840,.vote 3 4),(15492,.vote 5 6),(10367,.wait 1 2 1),(23693,.wait 5 6 5),(49608,.late 1 8)],0x100000028e55fa7b1000000222b791d6100000020c351d561000000259d5f09a10000001dc8cfb5c100000024edeb99b10000001ccbddc76100000021a5eafba100000019d15ba7c100000022f8d957210000001b244a03410000001ec07bdaa100000016ebec86c100000012330d49010000000e3b993b010000000f8e8796810000000b562a1a010000001d046c58210000001519dad17100000010a1e388010000000b1697b00100000005cae42ac1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,23,119],⟨[0],[1]⟩⟩,[(5066,.height 3),(29048,.wait 3 4 3),(65886,.late 1 8)],0x10000003706a14801000000357ee81fc100000031d3a9be01000000338ee67e010000002d9aa79781000000268ed0b601000000215bd92c01000000231715ec010000001d3de79a010000003b2cef06010000003162b0040100000024d11162010000001d740de801000000276dbaaa0100000016f5ea180100000027599b8f0100000016170a6e0100000027599b8f0100000016170a6e010000001cb3717a810000000eba06f401000000083bed6e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,23,127],⟨[0],[1]⟩⟩,[(34582,.vote 3 4),(7236,.successor 0),(6616,.wait 3 4 3),(51565,.late 1 8)],0x10000002f2ed029810000002f2ec8a4210000002a28cdba010000002c17b36f0100000026aa2df9810000002561dd4101000000201cc49a010000002081b85a010000001b16c44b0100000025685c17810000001f3d8d9a010000001cd06eb301000000170d255c01000000213ca884010000001592934c010000001912bf1c810000001149dc05010000001912bf1c810000001149dc050100000012e7f09f010000000b8692ae01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,1],⟨[0],[]⟩⟩,[(26566,.height 7),(10429,.vote 1 2),(26983,.vote 6 7),(10356,.both 1 2),(9595,.wait 5 6 5),(16071,.nested 6 7)],0x10000001a0c753cc10000001426610fc100000012df554d4100000018916759e100000011e2dcd9a1000000173494b4c1000000100774c541000000156b7ebd210000000edb37e621000000156b7ebd210000000edb37e62100000011854fa3810000000bba8e12310000000bba802301000000096201f0c1000000096201f0c1000000070983be810000000a7bd50cc100000005dd5294910000000258875a010000000e36786a610000000961dfd4e10000000e030644e10000000961e6a2c10000000ca6339fc100000007d19b0a410000000cd6cbbfa100000007d1a1d8210000000cd6cbbfa100000007d1a1d8210000000a7bb9958100000005dd3bb13100000004b0ea15010000000384af8fc10000000384af8fc10000000258750a8100000005cd6ca0210000000258878341000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,5,7,29,2],⟨[0],[1]⟩⟩,[(30585,.vote 1 2),(36538,.vote 6 7),(1430,.both 1 2),(8051,.wait 6 7 7),(8051,.late 1 6),(15346,.late 1 8)],0x10000001576608f41000000114effafa1000000102f8fd1c100000010e80fe4410000000db88940a10000001313840da10000000dccb350210000000e5403ca610000000b658313c10000000e5403ca610000000b658313c10000000b9993cf0100000008ff4af62100000008ff44fbc100000007329c642100000007329c64210000000565f3cc810000000678eeb331000000047fa57b1100000001cca29d4100000008ecb7c50100000008b39935c10000000732ba480100000007807a29c100000005ff9b3c0100000005ff9b3c01000000047fb46d0100000003995d240100000002b305db0100000002b305db0100000001ccae920100000001ccae9201000000000000000,0x8002000000000000400000000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,3],⟨[0],[1]⟩⟩,[(19441,.vote 1 2),(35257,.vote 6 7),(11187,.both 1 2),(3332,.wait 6 7 7),(10365,.late 1 6),(7034,.late 1 7),(13384,.late 1 8)],0x100000019e3450da100000012dac2115100000012a3c101e1000000189fba7e6100000011aa5b148100000017145a83210000000fd4d6776100000015a24aba010000000eac43640100000015a24aba010000000eac43640100000011b91555310000000b9574cc010000000b957c6d010000000944616781000000094461678100000006f34662010000000ab90f5ca100000005cab13e41000000025110570100000009449311e10000000944882a0100000007b91d46e100000007b9125f0100000007b9125f0100000005cacbf28100000004a24b68010000000379b88e010000000379b88e01000000025125b4010000000251170e01000000000000000,0x20000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,5],⟨[0],[1]⟩⟩,[(19727,.vote 6 7),(18097,.wait 1 2 1),(13817,.nested 6 7),(17271,.late 1 6),(31088,.late 1 8)],0x1000000291968cf310000001e7324a9c10000001df8aea7610000002815dd54610000001d6f7992d1000000249c71aec1000000196c30310100000024238f05410000001872f8c0c100000024238f05410000001872f8c0c10000001d9c646ba1000000134d4a65e1000000134d4d25010000000f710a26410000000f710a26410000000b94c7278100000012079b6f6100000009a6a2e90100000003dc412a0100000017b9f91d010000000f710fa48100000015cbd6b3410000000cde3542c100000015cbd6b3410000000cde3542c10000001207a0eda100000009a6a77ce100000007b889a70100000005ca673d4100000005ca673d4100000003dc44d3810000000a370838c100000003dc412a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,7],⟨[0],[1]⟩⟩,[(19371,.vote 1 2),(31421,.vote 6 7),(14010,.both 1 2),(11733,.late 1 6),(11733,.late 1 7),(11733,.late 1 8)],0x10000001d1c4dabf100000014ec100ab100000014c85b4d710000001c4692bb4100000013ff2da4c100000019f841afc100000011a44f514100000019067cbe01000000109bfebe0100000019067cbe01000000109bfebe0100000014880176a10000000d1cd696010000000d1cd696010000000a7d7878010000000a7d78780100000007de1a5a010000000c8a5e0741000000068e6b4b01000000029f5e1e010000000a7d78780100000008bde4640100000008bde46401000000068e6b4b01000000053ebc3c0100000003ef0d2d0100000003ef0d2d01000000029f5e1e01000000029f5e1e01000000000000000,0x4000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,9],⟨[0],[1]⟩⟩,[(48415,.vote 1 2),(6202,.vote 6 7),(3707,.both 5 6),(18786,.nested 6 7),(22890,.late 1 8)],0x10000001553b5c6410000001164f8ea810000001035ef0a410000000dfc6c23710000000d6e415cc100000014d918c9a10000000eae95aaa10000000c37160fb10000000ba11fb2110000000b2a59acb10000000a94634f110000000929a01721000000088bde22910000000a4f80053100000008f438d27100000007e77c6f710000000650d1bae100000002ef85ca4100000002422ca7d100000000ead5300100000010ba2181b10000000b7a7392b1000000092d48b76100000008e268322100000006953d56d10000000642913aa100000006a923da71000000047b275ae10000000145f839f100000000e3b4efe1000000000000000,0x1000,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,11],⟨[0],[1]⟩⟩,[(46877,.vote 1 2),(23582,.vote 6 7),(9847,.late 1 6),(9847,.late 1 7),(9847,.late 1 8)],0x10000001acfd7ffa100000015bc95afc100000014357e81a1000000145be9448100000010c84e204100000017d80a4701000000113db0c901000000113db0c9010000000df0840a01000000113db0c9010000000df0840a010000000df0840a010000000b013fd2010000000b013fd20100000008cdcca80100000008cdcca801000000069a597e0100000007b413130100000005809fe9010000000233732a0100000009899db60100000007562a8c0100000005809fe901000000034d2cbf010000000233732a010000000233732a01000000000000000,0x8,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,13],⟨[0],[1]⟩⟩,[(11199,.vote 1 2),(18720,.vote 6 7),(15800,.both 1 2),(12063,.nested 6 7),(15078,.late 1 6),(27141,.late 1 8)],0x100000023f50174d10000001a49fb4b310000001a00509cd100000021f473c2e100000018baaa40d10000002068f5f90100000016744521010000001f7480cbc100000015584a08410000001e8e6b6dc1000000148ef7560100000019c490564100000010d9e76fa100000010023ba4e10000000d7b250ac10000000cce9504410000000a1c5a68810000000fa8306f81000000086cecda01000000035ec5240100000012f520a2810000000b3bfa9c410000000fa840ea41000000086cfa95a1000000050e3830c1000000035ed0208100000008d8b04101000000035ec52401000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,5,7,29,15],⟨[0],[1]⟩⟩,[(42200,.vote 1 2),(25309,.vote 6 7),(10830,.late 1 6),(10830,.late 1 7),(10830,.late 1 8)],0x10000001d7d0b0ae100000017e8151f210000001639f34ee1000000166433d901000000127531a8810000001a3963ee0100000012f64c320100000012f64c32010000000f54c0540100000012f64c32010000000f54c054010000000f54c054010000000c1a7ce4010000000c1a7ce40100000009aeca500100000009aeca5001000000074317bc010000000878f10601000000060d3e7201000000026bb294010000000811a89801000000060d3e720100000003a18bde01000000026bb29401000000026bb29401000000000000000,0x2000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,21],⟨[0],[1]⟩⟩,[(9781,.vote 1 2),(10436,.vote 6 7),(15481,.wait 1 2 1),(11113,.both 3 4),(11820,.nested 6 7),(14775,.late 1 6),(26594,.late 1 8)],0x10000001e0a5d55e1000000174f3c93e100000016fdd71a910000002000caea31000000172c466951000000181c21cfb10000001105c76df10000001873448851000000113158ca4100000022786b3c810000001806a21b110000001954a3ee61000000108304b30100000010247a05110000000a3f58bda10000000fe0370ba100000009e82eb2010000000f6c6de9610000000841825981000000034d60040100000016e99b2e810000000e1e820f110000000f6c83e261000000084194a901000000079ec701a1000000034d6eaa0100000008bd11b6c1000000034d6eaa01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,5,7,3,0,0,0,0,0,0] [0,0,1,1,5,7,29,21,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated2) (Vetted.join (Vetted.all validated3) (Vetted.all validated4))) (Vetted.join (Vetted.all validated5) (Vetted.join (Vetted.all validated6) (Vetted.all validated7)))) (Vetted.join (Vetted.join (Vetted.all validated8) (Vetted.join (Vetted.all validated9) (Vetted.all validated10))) (Vetted.join (Vetted.all validated11) (Vetted.join (Vetted.all validated12) (Vetted.all validated13))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated14) (Vetted.join (Vetted.all validated15) (Vetted.all validated16))) (Vetted.join (Vetted.all validated17) (Vetted.join (Vetted.all validated18) (Vetted.all validated19)))) (Vetted.join (Vetted.join (Vetted.all validated20) (Vetted.join (Vetted.all validated21) (Vetted.all validated22))) (Vetted.join (Vetted.join (Vetted.all validated23) (Vetted.all validated24)) (Vetted.join (Vetted.all validated25) (Vetted.all validated26)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated27) (Vetted.join (Vetted.all validated28) (Vetted.all validated29))) (Vetted.join (Vetted.all validated30) (Vetted.join (Vetted.all validated31) (Vetted.all validated32)))) (Vetted.join (Vetted.join (Vetted.all validated33) (Vetted.join (Vetted.all validated34) (Vetted.all validated35))) (Vetted.join (Vetted.join (Vetted.all validated36) (Vetted.all validated37)) (Vetted.join (Vetted.all validated38) (Vetted.all validated39))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated40) (Vetted.join (Vetted.all validated41) (Vetted.all validated42))) (Vetted.join (Vetted.all validated43) (Vetted.join (Vetted.all validated44) (Vetted.all validated45)))) (Vetted.join (Vetted.join (Vetted.all validated46) (Vetted.join (Vetted.all validated47) (Vetted.all validated48))) (Vetted.join (Vetted.join (Vetted.all validated49) (Vetted.all validated50)) (Vetted.join (Vetted.all validated51) (Vetted.all validated52)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H2_R1_H3_R1.H3 := by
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
