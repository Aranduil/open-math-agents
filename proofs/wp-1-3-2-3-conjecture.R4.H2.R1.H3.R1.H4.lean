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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,5,7,29],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,7,63],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,1,5,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,29],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,5,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,1,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,1,7,2,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,2,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,7],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,5,7,29,21,0,0,0,0,0] [0,0,1,1,7,2,7,0,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,5,7,29],⟨[],[0]⟩⟩,[(16906,.height 6),(27070,.height 7),(28955,.vote 2 3),(21988,.wait 2 3 2),(5082,.slope 6 7)],0x10000001fdaff9f810000001d65eab3810000001590a7e881000000131b92fc810000001df2ff170100000013902d818100000019b9e465010000000f6f8cae010000001b0b7449010000000f6f8cae010000001b0b7449010000000f6f8cae0100000014c2c365810000000addea690100000009d453b001000000075f3ec401000000075f3ec40100000004ea29d8010000000cbf6ca30100000004ea29d801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,31],⟨[],[0]⟩⟩,[(1764,.height 6),(27288,.height 7),(70948,.vote 2 3)],0x10000001a5e697801000000171f3a440100000013e00b100100000010a0dbdc0100000010a0dbdc010000000d61aca80100000013e00b10010000000d61aca8010000000d61aca8010000000a227d74010000000d61aca8010000000a227d74010000000a227d740100000006e34e40010000000c32dd2001000000092625d801000000092625d80100000006196e90010000000064efd801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,39],⟨[],[0]⟩⟩,[(11652,.height 4),(36228,.height 7),(8068,.vote 5 6),(9172,.both 2 3),(8040,.gap 4 6),(18343,.both 5 6),(8497,.successor 6)],0x100000023f55ec3b10000001e9b832bb10000001d5b15d381000000191aed87c10000001b4e7a9921000000191b0113a100000014b4492821000000104d76af410000001280f1b611000000104d7f03210000001280fd46b10000000fde7eb6f100000009b377c831000000078012ba610000001680757a110000000d3fe69bb10000000d3ff510810000000632c7d2010000000b00e81f310000000466bd77610000000466c90801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,7,47],⟨[],[0]⟩⟩,[(4955,.height 5),(44616,.height 7),(12665,.wait 2 3 2),(25808,.both 5 6),(11956,.successor 6)],0x10000002a91ac25e100000024e5724c01000000224636b3810000001e2653158100000020d9d6e6210000001d33638081000000213f04c261000000194862dc010000001d33695c8100000018557347010000001240264a610000000e99b432810000000e99b8c0c10000000af347f6010000001855641a0100000012400adf010000000af33af401000000074cd1f801000000074cd05401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,7,55],⟨[],[0]⟩⟩,[(53646,.height 7),(7344,.vote 2 3),(12187,.vote 4 5),(26823,.gap 4 6)],0x100000029a587130100000023a6b409010000002578a6fe810000001f79d3f4810000001ef9ed09010000001c7a6a6f8100000017a90df501000000137c2de08100000012fc46f501000000107cc45b810000001afab5ad0100000017fb4c28010000000efd0f99010000000bfda6140100000021b3458b0100000011fc791e01000000167b9765810000000bfda6140100000005fed30a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,63],⟨[],[0]⟩⟩,[(47704,.height 7),(52296,.vote 2 3)],0x10000002ffb66c8010000002aa69440010000002551c1b8010000001ffcef30010000001ffcef30010000001aa81ca8010000002551c1b8010000001aa81ca8010000001aa81ca80100000015534a20010000001aa81ca80100000015534a200100000015534a20010000000ffe77980100000015534a20010000000ffe7798010000000ffe7798010000000aa9a51001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,5,9],⟨[],[0]⟩⟩,[(14353,.height 5),(19309,.height 6),(17445,.vote 2 3),(20656,.vote 3 4),(13371,.both 2 3),(9910,.nested 3 4),(4955,.successor 4)],0x10000001782120451000000180fd418a10000000fc3ae4a710000000e6fe9d5e100000011a54ba5510000000ab1b8ef0100000011a51739010000000ab1a78cb10000000e6fef76d1000000080548de810000000ab1c9d1d100000004d0038201000000080556f0d1000000033557ac010000000b3a7568a100000004cfe2d1e1000000080544a151000000033549060100000003355447e1000000000000000,0x4108,5⟩,
  ⟨⟨[0,0,1,1,5,11],⟨[],[0]⟩⟩,[(12156,.height 5),(12156,.height 6),(40045,.vote 2 3),(35642,.vote 3 4)],0x10000001460ca0c0100000011a937a4010000000ef1a53c010000000c3a12d4010000000ade49a001000000090e92b0010000000c3a12d401000000090e92b001000000090e92b00100000006caee0401000000056f24d00100000004135b9c0100000004135b9c0100000002b792680100000004135b9c0100000002b7926801000000000000000,0x400,5⟩,
  ⟨⟨[0,0,1,1,5,13],⟨[],[0]⟩⟩,[(16234,.height 5),(16234,.height 6),(32831,.vote 2 3),(19578,.vote 3 4),(15123,.both 2 3)],0x1000000168443865100000014f36c72a10000000f02d3b9710000000d326250e100000013f514ef910000000c1863c801000000115281b6a100000009917794e100000010542c2e5100000009124ad6010000000c186fa8510000000571601a01000000091254bb9100000003a0eabc01000000091254bb9100000003a0eabc0100000003a0f2a6e1000000000000000,0x2020,5⟩,
  ⟨⟨[0,0,1,1,5,15],⟨[],[0]⟩⟩,[(12340,.height 5),(12340,.height 6),(41766,.vote 2 3),(33553,.vote 3 4)],0x100000014afc0e40100000011eda72c010000000f2b8d74010000000c6973bc010000000b0866e0010000000931ab10010000000f2b8d740100000009a75a04010000000931ab100100000006e5404c0100000005843370010000000423269401000000042326940100000002c219b80100000002c219b801000000000000000,0x4080,5⟩,
  ⟨⟨[0,0,1,1,5,21],⟨[],[0]⟩⟩,[(46240,.height 6),(8869,.vote 2 3),(18363,.both 2 3),(8506,.successor 3),(18022,.wait 4 5 4)],0x100000020438c7e410000001d667180a10000001669cbc51100000014969102410000001b32aad2f10000001262c0aa810000001496942fa10000000bc6c18be10000001262c3d7e10000000992dde0010000001cb8b2c391000000126d49ad21000000126d4da5d10000000a55dfc0010000000b03e7f2f10000000467f4ca810000000467f7f7e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,23],⟨[],[0]⟩⟩,[(40241,.height 6),(40540,.vote 2 3),(19219,.wait 4 5 4)],0x10000001d1656218100000018778fd791000000193d2067a100000014f166324100000016045446c10000001286c0b9e1000000103e8685010000000b8ba311010000000c9e91258100000009323157010000001789c26ee1000000111dda50110000000d7de9a90100000008fe9bc60100000004b2dfad41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,29],⟨[],[0]⟩⟩,[(64264,.height 6),(5044,.vote 2 3),(30692,.wait 2 3 2)],0x10000002eaa93df010000002a80e842c10000001fa8a128010000001be8207c010000002f3f0978410000001cba6e600100000024e02b3f0100000015de3888010000002596f9e681000000158bd2c8010000002596f9e681000000158bd2c8010000001b55b2b2c10000000e5d3730010000000780f15f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31],⟨[],[0]⟩⟩,[(47347,.height 6),(52653,.vote 2 3)],0x10000002a54de4801000000250a427f010000001fbfa6b6010000001a750aed010000001a750aed01000000152a6f24010000001fbfa6b601000000152a6f2401000000152a6f24010000000fdfd35b01000000152a6f24010000000fdfd35b010000000fdfd35b010000000a95379201000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,7,0],⟨[],[0]⟩⟩,[(47372,.height 6),(7655,.wait 4 5 4),(44973,.nested 5 6)],0x100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,0],⟨[0],[]⟩⟩,[(9250,.height 5),(25606,.vote 1 2),(4578,.vote 3 4),(58522,.vote 4 5),(764,.wait 3 4 3),(1280,.nested 4 5)],0x100000007eb77eb41000000078a4b3901000000067a8b5381000000067a8b538100000005b026984100000006b3c1660100000004bbdf420100000004bbdf420100000003bfee30010000000227ae5e0100000001c80c0c0100000000fa4ebe0100000000cb47bb4100000000d322448100000000a768650100000000a7686501000000008f7d59010000000077973c010000000047c124010000000047c12401000000002fd61801000000002fd12901000000000000000,0x1fc03843f0c20fc38701c00000,10⟩,
  ⟨⟨[0,0,1,1,7,1],⟨[],[0]⟩⟩,[(24576,.height 6),(17824,.vote 2 3),(33682,.vote 5 6),(7022,.wait 4 5 4),(14921,.nested 5 6),(1975,.slope 4 5)],0x100000014137c628100000011cdbe2ba10000000f8e4bba810000000d4cbd17810000000d4cbd17810000000a3d0c68810000000cf2ac84c100000008a1ca2d4100000008a1ca2d410000000679590181000000056534cfa1000000022876aa01000000092be383a100000006d359198100000006d359198100000004d7e3bf8100000005650d31c1000000033ca18441000000033ca1844100000002286bad810000000228806281000000000000000,0x3000,4⟩,
  ⟨⟨[0,0,1,1,7,2,0],⟨[],[0]⟩⟩,[(31225,.height 7),(6186,.wait 4 5 4),(32524,.nested 5 6),(30066,.nested 6 7)],0x10000001b971cec2100000016e48790210000001908e6e92100000013dc785261000000120b35e0610000000e8ed606210000001190b672810000000f4a3cad810000000d78fa3b810000000abe2fda0100000003f3916da100000001a616330100000014da3d4301000000103e883bc10000000b819f7f010000000c344b56010000000838f812010000000207ce05810000000042518a010000001a4b853a2100000015ba18a32100000017de77fc2100000012d3322a610000001101efb8610000000da6b8a3210000001087704a810000000e621f4a810000000c90dcd88100000009f73b3c01000000034dc594a10000000121731f0100000013d0f71b010000000f566ad8c10000000abaaae1010000000b8e7f7d0100000007b454fe0100000001832af181000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,2,0],⟨[0],[]⟩⟩,[(18820,.height 6),(21539,.vote 4 5),(31709,.vote 5 6),(4827,.wait 3 4 3),(9565,.nested 4 5),(12615,.nested 5 6),(925,.slope 3 4)],0x10000000feadedab100000010d49835810000000e2875d3210000000d88d3bc610000000b878a49310000000bd023fe210000000a66a7678100000009ddd35401000000085221b88100000006ef28b8b10000000429165a81000000095bcb95c100000007a0a56d9100000005fb7e43a1000000049f6e5fc1000000037794276100000003779db91100000001630d8e010000000b93f17a8100000009ad21dbb10000000a96db3681000000089c3f9b2100000007fc9d846100000006acdad8310000000643edc621000000058bf7f681000000050323e3010000000428f90e81000000037786d5b10000000162fb3e8100000005bc6bdbc100000004734ddfa1000000033566bbf1000000021483da41000000016302918100000001630a3941000000000000000,0x2069000000000,5⟩,
  ⟨⟨[0,0,1,1,7,2,1],⟨[],[0]⟩⟩,[(7184,.height 4),(23566,.height 7),(24786,.vote 5 6),(18589,.vote 6 7),(8323,.nested 5 6),(15944,.both 6 7),(1610,.slope 4 5)],0x10000001a1be32501000000168fd9ec4100000017adfac4810000001402af2c4100000013298c2a810000001041d0ae2100000010c7e090210000000ebdc562c10000000e03a761410000000bcb04b38100000009d3e31d4100000005e58355010000000d7f4274810000000acf87ddc10000000865329841000000068d4944c100000004e9f7326100000004e9fbc64100000001f730a9010000000db77ef3c10000000c25ec88410000000b4cc986810000000960a65ea100000008eb1dec2100000007dc9b134100000007227d11c100000005e572b88100000004e9e976c100000001f72203010000000640867f410000000476d1572100000002f2c60bc100000001f72eb28100000001f7325c01000000000000000,0x32000,5⟩,
  ⟨⟨[0,0,1,1,7,2,2],⟨[],[0]⟩⟩,[(1303,.height 4),(30501,.height 7),(12509,.vote 5 6),(12390,.vote 5 7),(8257,.wait 4 5 4),(14873,.nested 5 6),(20166,.nested 6 7)],0x10000001befde0a010000001809edfa010000001b29566b0100000016b6f54ba1000000146e2e8961000000127ad1e751000000112ff30621000000102b7897010000000e363bf0810000000cb47257c10000000a6518612100000005c665d94100000011ebf37a410000000ea13e7e610000000b8cc73d91000000093d6ded4100000006ee13d18100000005c665f831000000024f5f9a0100000011ebd9d7c10000000ea12885610000000b8cb4ee11000000093d5b9dc100000006ee052b8100000005c65cd071000000024f58470100000009d624df4100000007b31fb06100000005c6583c910000000376feec41000000024f549d81000000024f585fc1000000000000000,0x40,3⟩,
  ⟨⟨[0,0,1,1,7,2,3],⟨[],[0]⟩⟩,[(983,.height 4),(26836,.height 7),(21954,.vote 5 6),(11101,.vote 6 7),(6983,.wait 4 5 4),(12483,.nested 5 6),(19659,.both 6 7)],0x100000018dbc69d11000000156f072201000000174c0a1ae100000013e99602c10000001258556721000000106130bcb10000000fa9f094d10000000e73e38b010000000d1bf54ec10000000b8fecb5e100000009a29e215100000005c7ff0ba10000000d04f7b7d10000000a99293fa100000008abe602f1000000066c61211100000004d14b04f100000004d14fb22100000001ed59e5e10000000c342e6b4100000009a276182100000007b528e67100000005c7df044100000004d13d62a100000001ed4b3fe1000000066c4caba100000004d139f87100000002e3ecc6c100000001ed48848100000001ed4c4241000000000000000,0x400,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,7,2,5],⟨[],[0]⟩⟩,[(24771,.height 7),(24484,.vote 5 6),(13448,.vote 6 7),(7327,.both 4 5),(11723,.nested 5 6),(18247,.both 6 7)],0x10000001652542df1000000134d425e6100000014dc92ce8100000011ad0e90c100000010e96881810000000ef1713e510000000e12be9cc10000000cc3d007d10000000c1c1d1f510000000a8c4b3fc100000008ca441421000000054624ac210000000c29934b6100000009db152a5100000007e94236f100000005bb9f9c31000000046520f0d100000004652584b100000001c20c396100000009e1379c0100000008ca46758100000005f4f2568100000005462693a100000004652584b100000001c20c3961000000046527e61100000001c20e20e100000001c211ca61000000000000000,0xc000,4⟩,
  ⟨⟨[0,0,1,1,7,2,7],⟨[],[0]⟩⟩,[(24702,.height 7),(24913,.vote 5 6),(13192,.vote 6 7),(7306,.both 4 5),(11690,.nested 5 6),(18196,.both 6 7)],0x100000016310e377100000013279e9e1100000014cdb89d4100000011a07a51a100000010841930e10000000ee6cdeb610000000df5aa95810000000cbac733210000000bc7063ba10000000a84d319c100000008c3fc9d31000000054268ed810000000c20de717100000009d406f81100000007e396240100000005b790f0d1000000046203a9b10000000461fa81f100000001c0cda48100000008c3fe2ba100000005426a2c410000000461fa81f100000001c0cda4810000000461fc106100000001c0cee34100000001c0c79041000000000000000,0xc000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,5,7,29,21,0,0,0,0,0] [0,0,1,1,7,2,7,0,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.join (Vetted.all validated2) (Vetted.all validated3)))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,5,7,29,21,0,0,0,0,0] [0,0,1,1,7,2,7,0,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,5,7,29,21,0,0,0,0,0] [0,0,1,1,7,2,7,0,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,5,7,29,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,93],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,29,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,11],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,29],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,7,63],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,9],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,21],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,11,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,23,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,11,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,11,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,15],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,13,21,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,61],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,85],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,93],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,125],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,21,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,13,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,61],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,23,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,13,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,61],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,13,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,15],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,15,21,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,85],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,93],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,21,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,15,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,23,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,15,29],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,15,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,5,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,15,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,21,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,53],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,61],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,21,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,23,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,29,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,61],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,29,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,29],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,5,31,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,31,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,5,31,63,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,21],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,29],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,5,31,63,127],false⟩ [⟨[0,1],[]⟩]]]],.split [.split [.leaf ⟨[0,0,1,1,7,2,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,3],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,2,5,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,34],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,69],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,5,127],false⟩ [⟨[0,1],[]⟩]],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,5,7,29,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,93],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,29,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,5,7,31,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,7,31,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,31,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,5,7,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,7,63],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,5,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,11],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,5,13,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,13,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,45],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,61],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,13,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,5,15,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,15,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,15,63],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,5,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,23],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,5,29,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,29,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,61],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,29,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,5,31,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,5,31,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,21],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,29],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,5,31,63],true⟩ [⟨[0],[1]⟩]]],.split [.split [.leaf ⟨[0,0,1,1,7,1,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,2],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,3],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,5],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,7],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,9],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,11],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,13],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,15],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,23],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,31],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,33],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,35],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,37],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,39],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,41],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,43],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,45],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,47],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,55],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,1,63],true⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,2,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,2,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,7],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,5,7,29,21,0,0,0,0,0] [0,0,1,1,7,2,7,0,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,5,7,29,21],⟨[0,1],[]⟩⟩,[(5086,.height 5),(12356,.height 7),(51605,.vote 1 2),(18138,.vote 3 4),(5546,.vote 6 7),(6039,.nested 6 7),(1231,.slope 5 6)],0x10000000ed26079410000000cdf5b73410000000cdf5b73410000000ace373ec10000000e2ae8c5010000000a44deb90100000009c9d49d610000000851d9b3010000000a3350b44100000008b6a3174100000008020154a100000006b750592100000007cc199641000000054f85b84100000005a5e932c1000000043c6d868100000004b4df44010000000387a773010000000169762e0100000005aa8bb8c1000000047a408d41000000043f8a08c1000000032fa8e621000000021e41bfc10000000169812a81000000021e3145010000000169762e01000000000000000,0x20200002,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,23],⟨[0,1],[]⟩⟩,[(63,.height 5),(63,.height 6),(9352,.height 7),(36490,.vote 1 2),(19392,.vote 3 4),(12270,.vote 5 6),(22370,.vote 6 7)],0x10000000a8a75aa01000000097b4ab801000000097b4ab801000000086bd2de810000000a8b0f7901000000086cb99501000000086cb99501000000075d8ea301000000086cb99501000000075d8ea301000000075f5c10010000000650311e010000000759f3c901000000053f38bf01000000053f38bf010000000431db3a01000000032bb36901000000021e55e4010000000217203001000000000c9dfb01000000000ad08e01000000000568470100000000039ada0100000000039ada01000000000000000,0x80000000000010488800800000,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,29],⟨[0,1],[]⟩⟩,[(594,.height 5),(594,.height 6),(5682,.height 7),(21943,.vote 0 1),(44890,.vote 1 2),(10312,.vote 3 4),(4000,.vote 5 6),(11985,.vote 6 7)],0x10000000730e58801000000066c582601000000066c58260100000005a4f5ab010000000700c632010000000577ab6e01000000053f14200100000004b31e0c01000000053f14200100000004b31e0c01000000047a86be01000000042d734c0100000004c6ea6801000000035fccd001000000035fccd00100000002ac3e0401000000019a195a0100000001891ac4010000000145206c010000000087f4b0010000000065f784010000000021fd2c010000000032fbc2010000000021fd2c01000000000000000,0x80001208808030801004200c4822100610100001808000006,7⟩,
  ⟨⟨[0,0,1,1,5,7,29,31],⟨[0,1],[2]⟩⟩,[(3819,.height 5),(44179,.vote 1 2),(4748,.vote 6 7),(20429,.both 1 2),(6396,.late 2 6),(10215,.late 2 7),(10215,.late 2 8)],0x100000010e9c34fc10000000ff070a35100000018a2d95361000000113c365e010000001350781b610000000d677670e100000015dad7f3610000000e35bd98c100000015dad7f3610000000e35bd98c100000011b6a3bb010000000b120b23010000000b120b230100000008c989590100000008c98959010000000681078f010000000b484c666100000005b5447901000000024881ca0100000005b5447901000000024881ca01000000024881ca01000000000000000,0x8000002,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,31],⟨[0,1,2],[]⟩⟩,[(5038,.height 5),(5038,.height 6),(5038,.height 7),(69833,.vote 1 2),(9371,.vote 3 4),(5684,.vote 6 7)],0x10000000b12b87a010000000b12b87a01000000094a4855010000000c32ff4e0100000008d22ad20100000008d22ad2010000000721c0940100000008d22ad2010000000721c094010000000721c0940100000005a162240100000006c1a8f80100000004811b500100000004811b50010000000360d47c0100000003f0f7e60100000002d0b11201000000012046d40100000002d0b11201000000012046d401000000012046d401000000000000000,0x6,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,39],⟨[0,1],[]⟩⟩,[(6663,.height 6),(6663,.height 7),(54887,.vote 1 2),(8122,.vote 3 4),(23666,.vote 4 5)],0x10000000c13d259010000000a968fcf010000000a4c1e3101000000098d7cec010000000b2b730b010000000830edf70100000007724cb20100000006b3ab6d0100000007724cb201000000067420560100000005f50a280100000004f6ddcc0100000006545aca8100000004f6ddcc0100000004f6ddcc0100000003b926590100000002fa851401000000023be3cf01000000017d428a0100000003b9265901000000023be3cf01000000023be3cf01000000017d428a01000000000000000,0x8000080401800180002,7⟩,
  ⟨⟨[0,0,1,1,5,7,29,47],⟨[0,1],[]⟩⟩,[(2713,.height 6),(9350,.height 7),(51439,.vote 1 2),(33180,.vote 4 5),(3319,.slope 6 7)],0x10000000a1c65650100000008c34558010000000816b1a801000000076a254b010000000a1c656501000000076a254b0100000006bd919b010000000611053e01000000063bfe380100000004e2de2b0100000004e2de2b010000000389be1e01000000043651ce0100000002dd31c1010000000389be1e0100000002309e110100000002b23174010000000205a51701000000015918ba010000000205bb10010000000159276001000000000000000,0x40000002020001000018000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,29,55],⟨[0,1],[]⟩⟩,[(605,.height 6),(7621,.height 7),(40254,.vote 1 2),(18219,.vote 3 4),(33302,.vote 4 5)],0x10000000868bf8401000000077d667e01000000077d667e0100000006920d7801000000077d667e0100000005a6b4720100000005a6b4720100000004bb5b6c0100000003e1518d0100000002f5f8870100000003d002660100000002e4a9600100000004bb5b6c0100000002e4a96001000000020a9f810100000001f9505a010000000368277c01000000028e1d9d0100000001b413be010000000033ed750100000000229e4e01000000000000000,0x600000000000000040100000000000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,5,7,29,63],⟨[0,1],[]⟩⟩,[(1853,.height 6),(6812,.height 7),(42096,.vote 1 2),(11700,.vote 3 4),(37539,.vote 4 5)],0x1000000091008390100000008181fde0100000007e31c1701000000072037830100000008181fde0100000006284f280100000005f34b6101000000053066cd0100000005419155010000000449a8fa010000000449a8fa010000000351c09f0100000005419155010000000351c09f010000000351c09f010000000259d84401000000030b9250010000000248adbc010000000185c92801000000006a078e01000000000000000,0x4000000000800800020000030000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,29,93],⟨[0,1],[]⟩⟩,[(15258,.height 7),(58186,.vote 1 2),(26484,.vote 5 6),(6,.both 1 2),(67,.wait 5 6 5)],0x10000000f50d2e6810000000d9c7925610000000d9d28ed610000000be86fad410000000f52f9b7e10000000be9daf0610000000bea8ab8610000000a35d178410000000bea8ab8610000000a35d178410000000a37ec83610000000883334341000000087f01c20100000006cc638d0100000006cc638d010000000519c558010000000373923421000000037174de81000000036911dc0100000000064c8c610000000004318141000000000000000,0x1000084000092030000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,95],⟨[0,1],[]⟩⟩,[(14532,.height 7),(58724,.vote 1 2),(26683,.vote 5 6),(62,.wait 5 6 5)],0x10000000e96f21c410000000cf72e90410000000cf72e90410000000b57959c810000000e98b836410000000b59311e410000000b59311e4100000009b9982a810000000b59311e4100000009b9982a8100000009bb33ac41000000081b9ab8810000000817b954010000000679bbe2010000000679bbe20100000004dbbe700100000004e8a8eec1000000034749e101000000033f8718010000000003e16481000000000000000,0x200010800002406000042002420002,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,127],⟨[0,1],[]⟩⟩,[(17597,.height 7),(66246,.vote 1 2),(16157,.vote 3 4)],0x100000011b3167f010000000fbba238010000000fbba238010000000dc42df1010000000fbba238010000000bccb9aa010000000bccb9aa0100000009d54563010000000bccb9aa0100000009d545630100000009d545630100000007ddd11c010000000bccb9aa0100000007ddd11c0100000007ddd11c0100000005e65cd50100000007ddd11c0100000005e65cd50100000003eee88e01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,2],⟨[0,1],[]⟩⟩,[(12474,.height 7),(46587,.vote 1 2),(28735,.vote 6 7),(2871,.wait 5 6 5),(7593,.nested 6 7),(1740,.slope 5 6)],0x10000000b4a002c5100000009aeceab91000000091fc4b3e1000000081335d6010000000af30116c100000008293c7ac100000007a5d5bc110000000695bf632100000007a5d5bc110000000695bf6321000000061ec6e85100000004f7e836310000000574612501000000045d1b9d41000000045d1b9d410000000345d6158100000002ba2ebcd100000001174b060100000006612e91510000000551a293910000000441af41010000000457b5e5c1000000034fde5121000000034fde5121000000023daca731000000022e80130100000001a2e00e4100000001a2e00e410000000117400981000000011740c441000000000000000,0x18000000060000000000300000000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,3],⟨[0,1],[]⟩⟩,[(12399,.height 7),(45967,.vote 1 2),(29511,.vote 6 7),(2926,.wait 5 6 5),(7545,.nested 6 7),(1653,.slope 5 6)],0x10000000ad04f5d2100000009a389aee10000000915fca691000000080a6be2310000000ae6593b010000000820df4101000000079ef716b10000000690052781000000079ef716b10000000690052781000000061b43c68100000004f6584a81000000056c8a4f010000000456d79c410000000456d79c41000000034124e98100000002b654e1210000000115bf8401000000054c8b9ee1000000043e4d94310000000454c0f301000000034ec69b81000000034ec69b81000000023ff98081000000022b4bc30100000001a078d24100000001a078d2410000000115a5e1810000000115b79681000000000000000,0xc00000000c0000000000e00000000800,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,5],⟨[0,1],[]⟩⟩,[(21585,.height 7),(25888,.vote 1 2),(18614,.vote 6 7),(13058,.wait 1 2 1),(7796,.wait 5 6 5),(13058,.nested 6 7)],0x10000000dfa0c71010000000d0616d4010000001522943e810000000e8856fee100000010375c1f810000000b1e2b9a0100000012b109ae010000000c121f7e0100000012b109ae010000000c121f7e010000000f6ae05a01000000098793d3810000000987897c01000000079fa1eb81000000079fa1eb8100000005b7ba5b0100000004c3d0ea4100000001e7eb3a010000000c8ef1b981000000079f9ad0010000000b9affc601000000065a5dd0010000000b9affc601000000065a5dd00100000009b31eac0100000004c3c7c28100000003cfc7ce0100000002dbd5da8100000002dbd5da8100000001e7e3e70100000001e7ef1b01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,7],⟨[0,1],[]⟩⟩,[(12542,.height 7),(54293,.vote 1 2),(20864,.vote 6 7),(2573,.wait 5 6 5),(7644,.nested 6 7),(2084,.slope 5 6)],0x10000000a96f7b3610000000930235961000000090fe06731000000080e882c510000000a76b4c13100000007a90c0d31000000078a41eb81000000067fcbf691000000078a41eb81000000067fcbf6910000000604a36fd100000004db6359310000000579543c01000000046110300100000004611030010000000348cc240100000002bcb07a710000000118440c0100000004399a02510000000336fe8ce10000000336fe8ce1000000021eb7f581000000023088180100000001a466120100000001a46612010000000118440c0100000001184922c1000000000000000,0x800000c000000000c00020400c0000c00000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,31,9],⟨[0,1],[]⟩⟩,[(12173,.height 7),(46525,.vote 1 2),(34062,.vote 6 7),(100,.successor 4),(2715,.both 5 6),(4424,.nested 6 7)],0x10000000b299a5d5100000009cd54a65100000009deca03910000000861559f710000000bc950ec2100000008d17c522100000008ddc06801000000075e24021100000008752134010000000706f4ac11000000076311b3d100000005f56ef4b1000000062dd173f1000000054eafdef10000000503f502f1000000041d931fe100000002fab77a5100000001bb66be0100000003fe02952100000002c194b92100000002cdd8cf01000000022befc8110000000230dd79d100000001a0ee19b100000000fa2f03f100000000a6c5a3e100000000a6c5a3e1000000000000000,0x8000000003804810600c007009020c01c0001002007009020c00c00300006,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,5,7,31,11],⟨[0,1],[2]⟩⟩,[(41641,.vote 1 2),(13694,.vote 6 7),(8640,.both 1 2),(3034,.gap 1 3),(2264,.wait 5 6 5),(8385,.nested 6 7),(5741,.late 2 6),(16602,.late 2 8)],0x10000000d9464df210000000c7551f4210000000fa8414c810000000c1d022a21000000112a321da10000000c8cf4e4810000000f950c32810000000ba1de07c10000000e1b74cb210000000a4b62dc010000000cd505b401000000092ef2486100000007bffcb2210000000758be564100000006333030c100000005828e4b8100000004977a2d8100000001d62e3601000000061f532781000000061f5365c100000004977ec16100000002c14acf4100000001d631df8100000001d6338801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,11],⟨[0,1,2],[]⟩⟩,[(10368,.height 7),(53965,.vote 1 2),(28888,.vote 6 7),(93,.successor 4),(2542,.both 5 6),(4143,.nested 6 7)],0x10000000841cbe95100000008434e68e1000000070a6c56e100000009c4b93ac10000000773763ac10000000737ce89c100000006353441e10000000711333cc100000005e3a4bda100000005fea0c4010000000500fb59010000000518448b410000000464d04c21000000041ee791a10000000364a3e14100000002806da6f100000001643286010000000294c565c100000002089cafe100000001867d0a0100000000ea51fd21000000009c3ed541000000009c2532c1000000000000000,0x2000000006002041801c00840801002,7⟩,
  ⟨⟨[0,0,1,1,5,7,31,13],⟨[0,1],[]⟩⟩,[(12882,.height 7),(47747,.vote 1 2),(773,.vote 5 6),(32638,.vote 6 7),(82,.successor 4),(2235,.both 5 6),(3642,.nested 6 7)],0x10000000c1c17faa10000000aab8964a10000000ac5064c1100000009339f6b010000000c42805c210000000961633021000000099e2944110000000811ed0e91000000094debc48100000007ca3205110000000807d20d210000000688f5af8100000007014a323100000005f7c04a7100000005ba448b7100000004aac00ae100000003234abfc10000000210b79001000000026070d3e100000001dfc65e9100000001eeee279100000001786d91f100000000cdf56271000000008950eae100000000894997e1000000000000000,0x800000006024083006003001020c01c0040100380420401800c006,7⟩,
  ⟨⟨[0,0,1,1,5,7,31,15],⟨[0,1],[2]⟩⟩,[(1666,.height 5),(37689,.vote 1 2),(13457,.vote 6 7),(16285,.both 1 2),(7238,.nested 6 7),(7381,.late 2 6),(16285,.late 2 8)],0x10000000ee08732910000000dffefb2210000001495cf3b210000000ed67d2d7100000010d70033a10000000c104a422100000012794b71210000000ccea6b781000000124fe0e7210000000c55daa5010000000f39ef47a10000000a1c6739c1000000099affc8c10000000816bca48100000007af324b8100000006110c9101000000050e2f09010000000205ac6a0100000006bda17981000000050e3830c100000003088d9b810000000205b3bd010000000205ac6a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,15],⟨[0,1,2],[]⟩⟩,[(1176,.height 5),(9132,.height 7),(54044,.vote 1 2),(35607,.vote 6 7),(41,.nested 6 7)],0x10000000851d56d410000000851bc6701000000072adede210000000978d87f81000000072b046781000000072adede210000000604656e41000000072ab954c10000000603cf48c10000000603cf48c100000004dd304f81000000061db49e210000000518e0764100000005184a50c10000000413509f81000000028ec61201000000020830f201000000004a9f64c1000000004928070100000000046619410000000002eebb8100000000434a9001000000000000000,0x800080008038098e0e0702238140,8⟩,
  ⟨⟨[0,0,1,1,5,7,31,21],⟨[0,1],[]⟩⟩,[(5554,.height 5),(9998,.height 7),(54497,.vote 1 2),(18082,.vote 3 4),(7426,.vote 6 7),(4444,.nested 6 7)],0x10000000d337ced010000000b768aad010000000b768aad01000000099f1ca4010000000cc9867601000000094fa1f6010000000975c525010000000792afb60100000009cec5530100000007dcda87010000000811d0e0810000000635156b8100000006f3d0530100000004b7b93f0100000004f74ba90100000003b976ea01000000031a818e01000000013dcd6c01000000057676590100000004237243010000000458689c81000000031a93dd8100000001dcca1b01000000013ddc1201000000013dcd6c01000000000000000,0x100200000000006,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,23],⟨[0,1],[]⟩⟩,[(58,.height 5),(10025,.height 7),(43819,.vote 1 2),(18429,.vote 3 4),(5484,.vote 5 6),(22139,.vote 6 7),(47,.nested 6 7)],0x10000000b3990ef410000000a1916d6410000000a1916d64100000008f855f0410000000ab9860101000000087891cf01000000089836c2c1000000075817b60100000008987b9bc10000000758e08441000000077a0bba410000000659e7b08100000007d55ea2410000000597bc0c410000000598682ac1000000047940d0810000000241955401000000023af21c01000000000bb91941000000000a0acd0100000000050ae4c100000000035c98810000000003519c01000000000000000,0x44000104182020084181018410443081040402,7⟩,
  ⟨⟨[0,0,1,1,5,7,31,29],⟨[0,1],[2]⟩⟩,[(658,.height 5),(46711,.vote 1 2),(4417,.vote 6 7),(16290,.both 1 2),(7240,.nested 6 7),(8393,.late 2 6),(16290,.late 2 8)],0x10000000e94ede2710000000db43bc7110000001428c397a10000000e9e16da81000000105884d7a10000000ba0e2404100000012539101f10000000c2b7b7a0100000012539101f10000000c2b7b7a010000000f8a4779e100000009d7f23381000000093c81b881000000076a723281000000076a72328100000005cc2b8281000000050eaf35810000000205d85c010000000981c7aea1000000050eaf35810000000205d85c010000000205e70201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,5,7,31,29],⟨[0,1,2],[]⟩⟩,[(4822,.height 5),(4822,.height 6),(4822,.height 7),(61408,.vote 1 2),(19266,.vote 3 4),(4860,.vote 6 7)],0x10000000a992f32010000000a992f320100000008e450d1010000000bad19f601000000087159aa010000000883bea60100000006d37984010000000883bea60100000006d3798401000000070175fa01000000056395d4010000000677809801000000044fab1001000000044fab1001000000033bc04c0100000002b1caea010000000113eac40100000003c5b5ae0100000002b1caea010000000113eac4010000000113eac401000000000000000,0x102200006,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,31],⟨[0,1],[2]⟩⟩,[(47704,.vote 1 2),(3868,.vote 6 7),(18810,.both 1 2),(1248,.nested 6 7),(9561,.late 2 6),(8001,.late 2 7),(10809,.late 2 8)],0x10000000fa86ac4110000000ebe6de631000000167b871e210000000feaa84e0100000011a80c92e10000000c6687588100000013d377eb710000000d2009114100000013d377eb710000000d200911410000001035fa9c210000000a43e0d1010000000a29195901000000080ef0cb01000000080ef0cb0100000005fdb565010000000557b64701000000022315b6010000000557b64701000000022315b601000000022315b601000000000000000,0x40000002,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,31],⟨[0,1,2],[]⟩⟩,[(3264,.height 5),(3264,.height 6),(5547,.height 7),(59577,.vote 1 2),(19143,.vote 3 4),(9205,.vote 6 7)],0x1000000097866f901000000097866f901000000080f5ea8010000000a332b790100000007803b9701000000078caf17010000000626c3a601000000078caf17010000000626c3a6010000000645e4660100000004ec6c75010000000629d357010000000431a7f5010000000431a7f50100000003359244010000000276363a81000000013d66e20100000001d2eb400100000000bac4800100000000bac48001000000000000000,0x81044040006,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,39],⟨[0,1],[]⟩⟩,[(5794,.height 6),(5794,.height 7),(52097,.vote 1 2),(13375,.vote 3 4),(22939,.vote 4 5)],0x10000000b020ce60100000009b683da0100000009b683da01000000086aface0100000009b683da01000000071f71c201000000071f71c20100000005d3e8b60100000006e8304001000000059ca73401000000059ca7340100000004511e2801000000058106730100000004511e280100000004511e2801000000033cd69e0100000001f14d9201000000014b890c01000000033cd69e0100000001f14d920100000001f14d9201000000014b890c01000000000000000,0x40200031180060000600002,8⟩,
  ⟨⟨[0,0,1,1,5,7,31,47],⟨[0,1],[]⟩⟩,[(1051,.height 6),(9162,.height 7),(48528,.vote 1 2),(1706,.vote 3 4),(35828,.vote 4 5),(3724,.slope 6 7)],0x1000000084ee26c01000000072ab02d01000000074317bc01000000061ee57d01000000081e134e0100000005d5aed00100000005d5aed00100000004b17c910100000004b17c9101000000038d4a5201000000038d4a5201000000026918130100000002f1b5380100000001cd82f90100000002691813010000000144e5d40100000001d2bf4e0100000001372a34010000000199d76f0100000001113a4a01000000000000000,0x2000000000c4200001800000380000002,8⟩,
  ⟨⟨[0,0,1,1,5,7,31,55],⟨[0,1],[]⟩⟩,[(2247,.height 6),(6735,.height 7),(44676,.vote 1 2),(11557,.vote 3 4),(34785,.vote 4 5)],0x10000000948e8c5010000000847eea3010000000847eea3010000000746f481010000000847eea3010000000645fa5f010000000645fa5f010000000545003d0100000004c4c5170100000003c3caf50100000004845e4601000000038364240100000005855fbb0100000003836b770100000002c2d0d3010000000282715501000000024211d7010000000181613a0100000000c0dc8f010000000080930a01000000000000000,0x8000000006008008008000030000000002,7⟩,
  ⟨⟨[0,0,1,1,5,7,31,63],⟨[0,1],[]⟩⟩,[(498,.height 6),(7267,.height 7),(41739,.vote 1 2),(11518,.vote 3 4),(38979,.vote 4 5)],0x100000007ebebf301000000070dc36401000000070dc36401000000062f9ad501000000070dc3640100000005517246010000000551724601000000047349b701000000047349b7010000000395212801000000039521280100000002b6f89901000000047349b70100000002b6f8990100000002b6f8990100000001d8d00a01000000026fbb4b01000000019fd23201000000001c7eec01000000000000000,0x20000000008404401001000000004400000000000000006,8⟩,
  ⟨⟨[0,0,1,1,5,7,31,95],⟨[0,1],[]⟩⟩,[(12745,.height 7),(47167,.vote 1 2),(25687,.vote 3 4),(14386,.vote 5 6),(15,.wait 5 6 5)],0x10000000cd05c0a810000000b63b8df810000000b63b8df8100000009f70f6ad10000000cd07d3a2100000009f736e42100000009f736e421000000088a9e074100000009f736e421000000088a9e0741000000088b019621000000071e68b9410000000889adb10100000005b143150100000005b143150100000004450dc70100000002db27028100000002d94656010000000000f05641000000000000000,0x80000000020000000002,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,127],⟨[0,1],[]⟩⟩,[(6698,.height 7),(26978,.vote 0 1),(55991,.vote 1 2),(10333,.vote 3 4)],0x100000006bcae8e0100000005fd0cf00100000005fd0cf001000000053d6b520100000005fd0cf001000000047dc9b401000000047dc9b40100000003be281601000000047dc9b40100000003be28160100000003be28160100000002fe867801000000047dc9b40100000002fe86780100000002fe867801000000023ee4da01000000023ee4da01000000017f433c01000000000000000,0x2000000c000800020006,6⟩,
  ⟨⟨[0,0,1,1,5,7,39],⟨[0,1],[]⟩⟩,[(15563,.height 6),(22053,.vote 1 2),(16367,.vote 4 5),(550,.successor 0),(7486,.both 1 2),(8036,.successor 2),(8036,.both 3 4),(14972,.both 4 5),(6936,.successor 5)],0x100000009a56d43a10000000995aff84100000009531753c1000000085c4a25e100000009935fce8100000005d9e26b0100000005eac8704100000004f3f9a40100000007b694cec1000000066d78028100000003db4e9d8100000002e47c948100000008ad5c78c100000004d21bc98100000004d213b1a100000001eda4120100000004d2154e2100000001eda55c0100000001ed9ee281000000000000000,0x10000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,47],⟨[0,1],[]⟩⟩,[(18767,.height 6),(43558,.vote 1 2),(13858,.vote 4 5),(219,.successor 0),(5958,.both 1 2),(12136,.both 4 5),(5504,.successor 5)],0x10000000d2496ae210000000bafda1f010000000d2365db210000000bafd403410000000ea845ff410000000a444d49c10000000bac714f010000000a37bf2c01000000075086266100000005dcf3174100000005d9919a410000000464de400100000009cd8bc28100000007587a83c100000004725f570100000002f6ea3a0100000002e977c901000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,5,7,55],⟨[0,1],[]⟩⟩,[(13831,.height 6),(44296,.vote 1 2),(25750,.vote 4 5),(2885,.successor 2),(8061,.both 3 4),(5177,.successor 4)],0x10000000ad42fc5e100000009abf85a7100000009302164510000000838899a5100000007bcdf269100000005cda0ec9100000005cd95d12100000004d5fe072100000007bcb6bf210000000672933eb100000003de5f280100000002e6c75e01000000073333b501000000038be3312100000004d5ed7ce100000001ef2f940100000001ef280321000000000000000,0x220400006000,6⟩,
  ⟨⟨[0,0,1,1,5,7,63],⟨[0,1],[]⟩⟩,[(15945,.height 6),(52675,.vote 1 2),(31380,.vote 4 5)],0x10000000e418558010000000c7954ad010000000c7954ad010000000ab12402010000000e418558010000000ab12402010000000ab124020100000008e8f3570100000008e8f357010000000720c2ac010000000720c2ac0100000005589201010000000720c2ac01000000055892010100000005589201010000000390615601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,9],⟨[0,1],[]⟩⟩,[(342,.height 4),(11102,.height 5),(27241,.vote 1 2),(59394,.vote 2 3),(1750,.vote 4 5),(171,.both 1 2)],0x10000000847f2ccf10000000705c8efe100000004a1cc2921000000048004fe01000000034fc4f161000000033041f7c10000000355214e3100000003389aa20100000003d326e8b100000003b8e46e01000000029044efc1000000027b42f40100000000294bdba1000000001449dfe10000000025977251000000001391c401000000000a80fde1000000000000000,0x3347860769d082,7⟩,
  ⟨⟨[0,0,1,1,5,11,2],⟨[0,1],[]⟩⟩,[(10603,.height 6),(22777,.vote 1 2),(39079,.vote 2 3),(16870,.vote 5 6),(78,.nested 2 3),(88,.successor 3),(1332,.both 4 5),(6492,.nested 5 6),(2682,.slope 4 5)],0x1000000090b8cfaa100000007b0d66f2100000005da7f38e100000004ef1bee210000000550a1144100000004523d1201000000048ca1f821000000038e3b04210000000422ad02c100000003acee3041000000034a743a4100000002c1b1be8100000003102dc681000000024c25d52100000000eb3bba0100000004e8fce8010000000403e43981000000022d65728100000001b7bb16c100000001422265810000000160d8df4100000000eb3a4a810000000160e7854100000000eb48f081000000000000000,0x40000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,11,3],⟨[0,1],[]⟩⟩,[(3419,.height 4),(7977,.height 6),(31539,.vote 1 2),(37377,.vote 2 3),(15130,.vote 5 6),(3857,.nested 5 6),(701,.slope 4 5)],0x100000008fe5bafc100000007d3e74481000000069d3b2da100000005b3ac25c1000000069b4341c10000000570ced68100000005734d440100000004689eb2610000000455cd312100000003af03be410000000377d6fcc100000002c34259810000000311d3e001000000024d5ee80100000000ebbf90010000000424e9048100000002f06d75c100000002ceff1c41000000021b3fca610000000161a4d64100000000ebc3398100000001619f580100000000ebbf9001000000000000000,0x18000,6⟩,
  ⟨⟨[0,0,1,1,5,11,5],⟨[0,1],[]⟩⟩,[(3832,.height 4),(3832,.height 5),(4161,.height 6),(24513,.vote 1 2),(43801,.vote 2 3),(19862,.vote 5 6)],0x100000008e5672301000000079316400100000006c9d05f0100000005a52dd201000000071755578100000005a52dd20100000005a52dd20100000004776867010000000480d21201000000039c239701000000039c23970100000002b7751c01000000032062ae81000000023bb4338100000000ee182601000000036d13400100000002dae5600100000002dae5600100000002242c080100000001b689a0010000000148e738010000000148e7380100000000db44d00100000000db44d001000000000000000,0x210000000c000,6⟩,
  ⟨⟨[0,0,1,1,5,11,7],⟨[0,1],[]⟩⟩,[(2409,.height 4),(2409,.height 5),(4539,.height 6),(25240,.vote 1 2),(43663,.vote 2 3),(21740,.vote 5 6)],0x10000000786e62201000000067b316b0100000005c5a3c1c100000004d6a6ba0100000005dadc7f0100000004cf27c80100000004d6a6ba0100000003e1eb5c01000000041edbf2010000000358134601000000035813460100000002914a9a0100000002b7be5a0100000001f0f5ae010000000103b9420100000001cb7af40100000001589c370100000000cec421010000000089d816010000000089d81601000000000000000,0x1041208000000011000000002,7⟩,
  ⟨⟨[0,0,1,1,5,11,9],⟨[0,1],[]⟩⟩,[(7240,.height 4),(13033,.height 6),(24503,.vote 1 2),(37479,.vote 2 3),(3623,.vote 5 6),(7061,.gap 1 3),(1269,.successor 3),(5792,.nested 5 6)],0x10000000ab3929101000000095de16c010000000aef5a858100000007bf9369010000000d54d68601000000093975b1010000000b922b6e01000000078f18858100000007b55557010000000482f7630100000007a05cb001000000045ea1a1010000000565019901000000040bc30781000000019e55560100000008dc46b6010000000564eba001000000073c4b0301000000040bb0b801000000040172a601000000019e46b001000000026d6a0801000000019e46b001000000000000000,0x8000c0,6⟩,
  ⟨⟨[0,0,1,1,5,11,11],⟨[0,1],[]⟩⟩,[(5661,.height 4),(10190,.height 6),(30498,.vote 1 2),(41136,.vote 2 3),(3456,.vote 5 6),(4069,.gap 1 3),(460,.nested 2 3),(4529,.nested 5 6)],0x100000008f89c6f2100000007aad0c621000000085bf856210000000645fd1e210000000a7a90252100000007dc2ce1e100000008c073ade10000000645ffdd4100000005c3ed382100000003be23822100000005aa1ec62100000003be2556e1000000045e22ad010000000329d003010000000143ecce01000000045e282b410000000329d496e10000000143f077810000000206ca0f010000000143ecce01000000000000000,0xc2000700,7⟩,
  ⟨⟨[0,0,1,1,5,11,13],⟨[0,1],[]⟩⟩,[(5880,.height 4),(5880,.height 5),(5880,.height 6),(34096,.vote 1 2),(37538,.vote 2 3),(5715,.vote 5 6),(5011,.nested 2 3)],0x10000000b9a4e8f4100000009c576c18100000007fe81078100000006f5bb0c010000000e03afe04100000009f50a52410000000852e3d0010000000692481001000000052bdde981000000042317ee010000000541d3400100000003f15e7001000000060002fe810000000349240801000000015074d0010000000461856001000000034924080100000001f8af3801000000015074d001000000015074d001000000000000000,0x8000c0,6⟩,
  ⟨⟨[0,0,1,1,5,11,15],⟨[0,1],[]⟩⟩,[(5008,.height 4),(5008,.height 5),(5008,.height 6),(34483,.vote 1 2),(46152,.vote 2 3),(4342,.vote 5 6)],0x10000000b3199c0010000000983c2b0010000000889053c010000000716e1600100000008f47b00010000000716e160010000000716e160010000000598cce0010000000598cce001000000047a3d8001000000047a3d8001000000035bae200100000003eaf5d00100000002cc667001000000011e8f600100000002cc667001000000011e8f6001000000011e8f6001000000000000000,0x20000c002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,5,11,21],⟨[0,1],[]⟩⟩,[(3342,.height 5),(6281,.height 6),(26984,.vote 1 2),(49531,.vote 2 3),(13863,.vote 5 6)],0x1000000088effff01000000077baf0a0100000006685e150100000005550d20010000000608c08b0100000004f56f960100000005550d20010000000441bc2b0100000005b4aaaa0100000004a159b50100000004a159b501000000038e08c00100000002cecdac01000000021b1a4101000000016766d601000000017e762801000000011ed89e01000000011ed89e0100000000bf3b1401000000000000000,0x300000000800002,6⟩,
  ⟨⟨[0,0,1,1,5,11,23,2],⟨[0,1],[]⟩⟩,[(10524,.height 7),(38162,.vote 1 2),(13950,.vote 2 3),(5831,.vote 5 6),(20717,.vote 6 7),(97,.successor 2),(146,.successor 3),(195,.successor 4),(3976,.both 5 6),(6401,.nested 6 7)],0x10000000be21012410000000a8e23328100000008c07bf16100000007d542f6810000000854c52cc1000000075f38f7010000000768fc7501000000067368ec4100000007bf8b9fe100000006e93f3dc1000000066c3fef4100000005876acc01000000049b8c9e8100000003afadedc100000002c3bafe8100000003124dcf01000000024dbec7c100000000ebeb820100000006db496ec100000005fd525001000000042594ee8100000003af8aef010000000339b0a54100000003af86f6c100000002c3a8460100000001d7ca18810000000161e128c100000000ebe3fa810000000161cd048100000000ebe05101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,11,23,3],⟨[0,1],[]⟩⟩,[(10655,.height 7),(38427,.vote 1 2),(13912,.vote 2 3),(5626,.vote 5 6),(20429,.vote 6 7),(99,.successor 2),(148,.successor 3),(197,.successor 4),(4026,.both 5 6),(6481,.nested 6 7)],0x10000000b93741be10000000a9808b4a100000008dc21b3a100000007ee04f9c1000000086f549d010000000776b654e100000007805ee8410000000687c7f32100000007d847afb100000006ff4e94810000000680b9e0c100000005990ae1c100000004aa303d2100000003bb50816100000002cc8617c1000000031c1fb981000000025516d0d100000000eed6940100000006105b7b410000000432aaa9c100000003bb5c04e10000000343d8ed2100000003bb5f8e8100000002cc8725c100000001ddac81210000000166380f6100000000eed8efc1000000016641372100000000eed54641000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,11,23,5],⟨[0,1],[]⟩⟩,[(19127,.height 7),(39418,.vote 1 2),(17376,.vote 6 7),(4702,.both 1 2),(250,.successor 3),(250,.successor 4),(6812,.both 5 6),(11616,.nested 6 7),(448,.slope 5 6)],0x10000000d4bfb15010000000bc051826100000010cccfb1b10000000ce65083c10000000cc488b3210000000a12985dc10000000e5bff49810000000a8c7d5b410000000dea87b4810000000a61b789810000000bb10241010000000844d34cc100000006b712198100000006b710adc10000000509549581000000059887da0100000004326f366100000001adc86a010000000a5d52a87100000007262a8281000000087bc1d6810000000583241d410000000851eee041000000056dc75d4100000006a7a9030100000004125e43c100000002849ba4c100000001adc3c18100000002849ba4c100000001adc3c181000000000000000,0x200000000000,5⟩,
  ⟨⟨[0,0,1,1,5,11,23,7],⟨[0,1],[]⟩⟩,[(10328,.height 7),(32259,.vote 1 2),(23206,.vote 2 3),(9042,.vote 5 6),(14694,.vote 6 7),(144,.successor 3),(144,.successor 4),(3917,.both 5 6),(6267,.nested 6 7)],0x10000000b31b1e9a10000000a0e5411a1000000089f7c054100000007b71da1a1000000079a46d1a1000000067f259d31000000074cfc7121000000065a8fc4f100000007a28344e100000006cebd36a1000000065422bf0100000005723016610000000427f0a61100000003a176fd5100000002b918c7a100000003069208c10000000244ec6be100000000e85f4e010000000415a069a1000000032d4233f100000003a16fa5a100000002b9122c61000000015c88ba5100000000e85a2ba1000000015c8e389100000000e85dd521000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,11,23,9],⟨[0,1],[]⟩⟩,[(5923,.height 5),(5923,.height 6),(5923,.height 7),(26662,.vote 1 2),(39403,.vote 2 3),(5093,.vote 5 6),(5150,.vote 6 7),(5923,.gap 1 3)],0x10000000ba302f4010000000a501842010000000bf7bda08100000008fd2d90010000000cfad2170100000009ab875a010000000c515cbe0100000008f42f51010000000a5018420100000007aa42de010000000ac8719581000000077926d881000000069e957a01000000054baac80100000003f8c01601000000034f4abd01000000034f4abd010000000152eab20100000007f1802c01000000054baac80100000007480ad30100000004a2356f01000000069e957a0100000003f8c0160100000002a5d5640100000001fc600b010000000152eab2010000000152eab201000000000000000,0x80000060000,6⟩,
  ⟨⟨[0,0,1,1,5,11,23,11],⟨[0,1],[]⟩⟩,[(4799,.height 5),(4799,.height 6),(4799,.height 7),(28557,.vote 1 2),(42366,.vote 2 3),(5868,.vote 5 6),(4013,.vote 6 7),(4799,.gap 1 3)],0x10000000a03296f0100000008f08f95010000000a47cfe58100000007c80b61010000000a768c020100000007c80b610100000009ed3f1501000000073ebe740100000008f08f950100000006cb5be101000000090755a9010000000658d50801000000055d014201000000044a6768010000000337cd8e0100000002ae80a10100000002ae80a101000000011299da01000000044a67680100000003c11a7b010000000337cd8e01000000022533b401000000019be6c701000000011299da01000000011299da01000000000000000,0x200000300000,6⟩,
  ⟨⟨[0,0,1,1,5,11,23,13],⟨[0,1],[]⟩⟩,[(5122,.height 5),(5122,.height 6),(5122,.height 7),(35300,.vote 1 2),(30530,.vote 2 3),(5506,.vote 5 6),(8175,.vote 6 7),(5122,.nested 2 3)],0x10000000c4af7c7810000000ab7fa7f0100000009499fe00100000008248a94010000000e742cdf810000000acd0db2e100000009bb35060100000007ddb8b20100000008248a940100000006ff754801000000085d55270100000006a5b535010000000727c51b010000000494553001000000036f3fe40100000002dcb53e0100000002dcb53e010000000125154c010000000526dfd6010000000401ca8a010000000494553001000000036f3fe40100000001b79ff2010000000125154c010000000125154c01000000000000000,0x4000006000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,5,11,23,15],⟨[0,1],[]⟩⟩,[(4426,.height 5),(4426,.height 6),(4426,.height 7),(34929,.vote 1 2),(36087,.vote 2 3),(6064,.vote 5 6),(5217,.vote 6 7),(4426,.nested 2 3)],0x10000000b0f744b8100000009b33991010000000876a71601000000076b6ee2010000000c7d610d8100000009715a77e10000000868b0de0100000006eccde4010000000779651a01000000066e2ce601000000076b6ee20100000005ef8be801000000062edc670100000003f507f00100000002f7c5f401000000027924f601000000027924f60100000000fd41fc01000000037666f20100000002f7c5f401000000017be2fa0100000000fd41fc0100000000fd41fc01000000000000000,0x10000,6⟩,
  ⟨⟨[0,0,1,1,5,11,23,21],⟨[0,1],[]⟩⟩,[(4161,.height 5),(7490,.height 7),(37495,.vote 1 2),(30827,.vote 2 3),(9424,.vote 5 6),(7273,.vote 6 7),(3329,.nested 6 7)],0x10000000b58cdc2c10000000a0b7749c100000008be20d0c10000000770ca57c1000000084714bdc100000006f9be44c10000000770ca57c1000000062373dec1000000085ee4528100000006f9be44c100000006f9be44c10000000594983701000000045f1152c10000000388c6ecc100000002ca4c1b810000000319a5d40100000002533c5f0100000000ee18260100000004a683ba8100000003b869bfc100000003b869bfc100000002ca4fc50100000000ee1bcf81000000016524390100000000ee182601000000000000000,0x1000000000002,6⟩,
  ⟨⟨[0,0,1,1,5,11,23,23],⟨[0,1],[]⟩⟩,[(3622,.height 5),(6520,.height 7),(31293,.vote 1 2),(35478,.vote 2 3),(12225,.vote 5 6),(7965,.vote 6 7),(2898,.nested 6 7)],0x100000009e0961d8100000008be6be381000000079c41a981000000067a176f810000000734a157810000000612771d81000000067a176f810000000557ed3581000000071589bf410000000612771d8100000005e902528100000004db927e0100000003ce22a981000000031398c181000000026dc93f0100000002b2d778010000000206219a0100000000cf40a401000000033d14df81000000026dd0920100000000cf47f7010000000136e0f60100000000cf40a401000000000000000,0x280000000000002,6⟩,
  ⟨⟨[0,0,1,1,5,11,23,29],⟨[0,1],[]⟩⟩,[(4505,.height 5),(4505,.height 6),(4505,.height 7),(39069,.vote 1 2),(33917,.vote 2 3),(9427,.vote 5 6),(4072,.vote 6 7)],0x10000000d171dbe010000000b9472ed010000000a11c81c01000000088f1d4b010000000990e48101000000080e39b001000000088f1d4b01000000070c727a01000000091000e601000000078d561501000000078d561501000000060aab44010000000508e40e0100000004071cd801000000030555a2010000000386393d0100000002847207010000000101c7360100000004071cd801000000030555a2010000000101c736010000000101c73601000000000000000,0x30002,5⟩,
  ⟨⟨[0,0,1,1,5,11,23,31],⟨[0,1],[]⟩⟩,[(4208,.height 5),(4208,.height 6),(4208,.height 7),(32255,.vote 1 2),(38666,.vote 2 3),(11864,.vote 5 6),(4589,.vote 6 7)],0x10000000c3a3020010000000ad10330010000000967d6400100000007fea9500100000008ef71f001000000078645000100000007fea9500100000006957c600100000008770da001000000070de0b001000000070de0b00100000005a4b3c00100000004b3eb200100000003c322800100000002d259e001000000034abe30010000000259f5900100000000f0c8a00100000002d259e00100000000f0c8a00100000000f0c8a001000000000000000,0xc0001000,5⟩,
  ⟨⟨[0,0,1,1,5,11,23,43],⟨[0,1],[]⟩⟩,[(6238,.height 6),(6238,.height 7),(38385,.vote 1 2),(45019,.vote 2 3),(4120,.vote 5 6)],0x10000000b2436040100000009bf45100100000009101e320100000007ab2d3e01000000085da5b80100000006f8b4c40100000007ab2d3e010000000645aeb00100000007dcbef9610000000671319a8100000006809e9401000000051bada0010000000593c3d00100000004a5cdd801000000037c5a620100000002c9e1e8010000000217696e010000000164f0f40100000002c9e1e8010000000217696e010000000164f0f401000000000000000,0x800000600000,6⟩,
  ⟨⟨[0,0,1,1,5,11,23,47],⟨[0,1],[]⟩⟩,[(6099,.height 6),(6099,.height 7),(37012,.vote 1 2),(46481,.vote 2 3),(4309,.vote 5 6)],0x10000000afcc1eb01000000099fc5190100000008dc6b5501000000077f6e830100000009ff3e0401000000076e5c6501000000077f6e8301000000062271b10100000007ba39c80100000006587ef8c100000006638f9d01000000050692cb0100000005e8478e01000000048b4abc010000000368780d0100000002b9f9a401000000020b7b3b01000000015cfcd201000000020b7b3b01000000015cfcd201000000000000000,0x800000600000,6⟩,
  ⟨⟨[0,0,1,1,5,11,23,63],⟨[0,1],[]⟩⟩,[(2588,.height 6),(9174,.height 7),(36543,.vote 1 2),(48206,.vote 2 3),(196,.vote 5 6),(3293,.slope 6 7)],0x100000009446ade0100000007f3e76801000000075c86f701000000060c03810100000008ad0a6d01000000060c038101000000060c03810100000004bb800b01000000060c03810100000004bb800b0100000004bb800b01000000036afc950100000004bb800b01000000036afc9501000000021a791f0100000002a106ec0100000001f8c5310100000001508376010000000150837601000000000000000,0xc000000,6⟩,
  ⟨⟨[0,0,1,1,5,11,23,87],⟨[0,1],[]⟩⟩,[(16802,.height 7),(55737,.vote 1 2),(14129,.vote 2 3),(4061,.vote 5 6),(205,.successor 2),(307,.successor 3),(409,.successor 4),(8350,.both 5 6)],0x100000010466f4cc10000000e745fc6c10000000c7c3464c10000000a95a8bac10000000b6a51a5c1000000099e1640210000000a728696c100000008a65284210000000b58c2ddb1000000099e1788410000000957d7478100000007aebc024100000005bf633b6100000004c7ae256100000003d00d04c10000000897cdd761000000071cf32d7100000003c16b0c0100000002e707456100000001ef577ec1000000000000000,0x40000000220000,5⟩,
  ⟨⟨[0,0,1,1,5,11,23,95],⟨[0,1],[]⟩⟩,[(15527,.height 7),(50199,.vote 1 2),(13491,.vote 2 3),(53,.both 1 2),(2630,.nested 2 3),(3238,.successor 4),(9050,.both 5 6),(5812,.successor 6)],0x10000000f620c39d10000000dba4178610000000c019088110000000a1efb23410000000bcebb3a3100000009c59fd2a10000000ab8b9f56100000008afa1736100000008e1ac29d100000008abcc976100000007d395c7e1000000073d152901000000056dcc53410000000457d3bf210000000341e9914100000006dd1ad131000000056dc12151000000022be59201000000022be82241000000000000000,0x1000000,4⟩,
  ⟨⟨[0,0,1,1,5,11,23,127],⟨[0,1],[]⟩⟩,[(15218,.height 7),(46824,.vote 1 2),(18016,.vote 2 3),(19941,.vote 5 6)],0x10000001101e79c010000000f4e83a6010000000d9b1fb0010000000be7bbba010000000d9b1fb0010000000be03af3410000000be7bbba010000000a3457c4010000000be7bbba010000000a3457c4010000000a3457c4010000000880f3ce010000000880f3ce0100000006cd8fd801000000051a2be20100000006cd8fd801000000051a2be2010000000366c7ec01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,11,29],⟨[0,1],[]⟩⟩,[(7194,.height 5),(7194,.height 6),(34367,.vote 1 2),(49091,.vote 2 3),(2154,.nested 2 3)],0x10000000b61ab2b8100000009d56e670100000007f3691041000000067f548001000000098b629781000000074f5b13e100000006f7ca6401000000055c258801000000067f5480010000000525804601000000055c25880100000004051c260100000003d15aa3010000000269774a01000000019ba4dc010000000269774a01000000019ba4dc01000000000000000,0x100002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,5,11,31],⟨[0,1],[]⟩⟩,[(6712,.height 5),(6712,.height 6),(34478,.vote 1 2),(51635,.vote 2 3),(463,.nested 2 3)],0x10000000afd976b410000000980d6e28100000007fe1fb8c1000000067a16b40100000007d31c054100000006427cd1010000000699e160010000000500366001000000069f2b9f810000000525bade01000000054039180100000003c028c80100000003213e6881000000024018780100000001801050010000000180105001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,11,43],⟨[0,1],[]⟩⟩,[(18231,.height 6),(22727,.vote 1 2),(47975,.vote 2 3),(597,.both 1 2),(955,.nested 2 3),(798,.successor 3),(8717,.both 4 5)],0x10000000d4c96ea710000000b72fe68c10000000ab09cebf1000000095b90e1b10000000c7ec3cd210000000a6740e401000000095b8d59f1000000084b432801000000065d13eeb1000000052cb3c691000000052cb202b10000000420fcdc21000000094dcecdd100000007b54c2ce100000004132faa0100000003232c7d31000000021773ad21000000000000000,0x8400000,5⟩,
  ⟨⟨[0,0,1,1,5,11,47],⟨[0,1],[]⟩⟩,[(16127,.height 6),(15195,.vote 1 2),(44127,.vote 2 3),(6086,.both 1 2),(3267,.successor 3),(9353,.both 4 5),(5846,.successor 5)],0x10000000a8a94838100000009d59288610000000c832d68f100000009010578f10000000b257e95e10000000839e40df10000000900f1947100000007843d4b0100000007190e9c810000000483f3ac510000000483e9ba110000000364a921a10000000688eba73100000005ad80c7c1000000024c489601000000023e84d6a1000000000000000,0x220000,5⟩,
  ⟨⟨[0,0,1,1,5,11,63],⟨[0,1],[]⟩⟩,[(17413,.height 6),(13008,.vote 1 2),(69580,.vote 2 3)],0x10000000f9184f8010000000d9f5459010000000bad23ba0100000009baf31b010000000d9f54590100000009baf31b0100000009baf31b0100000007c8c27c0100000009baf31b0100000007c8c27c0100000007c8c27c0100000005d691dd0100000007c8c27c0100000005d691dd0100000003e4613e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,13,2],⟨[0,1],[]⟩⟩,[(3358,.height 4),(3358,.height 5),(4667,.height 6),(26038,.vote 1 2),(35015,.vote 2 3),(27563,.vote 5 6)],0x100000008d2852701000000078cd99201000000062727bf0100000005a1a19e01000000084cff060100000005c1a7dc010000000501826801000000047bfc470100000004415cf40100000003bbd6d301000000035bc4190100000002d63df8010000000309cea701000000023dfe23810000000190926301000000010b0c42010000000420cdfe010000000360a88a0100000002807cd80100000002a083160100000001e05da2010000000120382e0100000000c025740100000000c0257401000000000000000,0x20080100000000000000002,6⟩,
  ⟨⟨[0,0,1,1,5,13,3],⟨[0,1],[]⟩⟩,[(3376,.height 4),(3376,.height 5),(5157,.height 6),(26165,.vote 1 2),(36359,.vote 2 3),(25566,.vote 5 6)],0x100000009565b27010000000801a30801000000068cb8b90100000005f92dba0100000008c2d0280100000006195fea01000000055832ca0100000004c4a7cb01000000049705aa0100000004037aab0100000003a2e41b01000000030f591c01000000033ec15701000000026253e58100000001baa0fd01000000012715fe0100000003654b10010000000283ebc00100000002a41df00100000001e2f0d0010000000121c3b00100000000c12d200100000000c12d2001000000000000000,0x100400800000004000000002,6⟩,
  ⟨⟨[0,0,1,1,5,13,5],⟨[0,1],[]⟩⟩,[(14887,.height 6),(28159,.vote 1 2),(13553,.vote 4 5),(23797,.vote 5 6),(5347,.both 1 2),(197,.successor 3),(5347,.both 4 5),(8713,.nested 5 6)],0x10000000a9cc54351000000099cb589c10000000c93c0ca2100000009522fbf110000000ba6c0eca100000008313592e10000000b3ebdba2100000007fd33f9a1000000086abfbe51000000055ff1dab100000006a8547411000000040b04aa6100000005eb4178a1000000035427f011000000035427f0110000000161477401000000070ea2fa21000000047db5a911000000066a43a42100000003d95d9da10000000446e9625100000001ecbf38b1000000033521d211000000014875c26100000003351d3e3100000001487218e100000001487218e1000000000000000,0x40090000000006,6⟩,
  ⟨⟨[0,0,1,1,5,13,7],⟨[0,1],[]⟩⟩,[(1713,.height 4),(1713,.height 5),(5501,.height 6),(23355,.vote 1 2),(42042,.vote 2 3),(25676,.vote 5 6)],0x100000007a391000100000006a429b30100000005946c450100000004f709be0100000006fbd31b0100000004fd04810100000004a55b190100000003fd9d3401000000044356530100000003a5f3cc010000000374f1690100000002d78ee20100000002cd33840100000001fece9a0100000001d8279501000000013ac50e010000000146ba940100000000f50bef010000000093072901000000006204c601000000006204c601000000000000000,0x4030a000608030460040040002,7⟩,
  ⟨⟨[0,0,1,1,5,13,9],⟨[0,1],[]⟩⟩,[(8057,.height 4),(14502,.height 6),(4972,.vote 1 2),(44239,.vote 2 3),(7283,.vote 5 6),(8057,.both 1 2),(6445,.gap 1 3),(6445,.nested 5 6)],0x100000009f88f5e110000000922fd76610000000e927e858100000009011acfc10000001071ae8fb10000000a0972f5c10000000fdda1b93100000009011292610000000a93c6a46100000005670de3c10000000af8695c2100000005670865810000000a769ed1f100000004809027010000000677e6f0c100000001cd06760100000009f0effe8100000004a25f93c10000000a768e57310000000480826b610000000677d9352100000001ccfb79810000000677e6f0c100000001cd067601000000035fb24aa1000000000000000,0xc1000c002,6⟩,
  ⟨⟨[0,0,1,1,5,13,11],⟨[0,1],[]⟩⟩,[(5974,.height 4),(5974,.height 5),(5974,.height 6),(34062,.vote 1 2),(35703,.vote 2 3),(6339,.vote 5 6),(5974,.nested 2 3)],0x10000000b8453ba8100000009ae4dcd01000000075817b60100000006ad2cd40100000010060530010000000a5938af01000000075817b60100000006ad2cd40100000004ac6c2e010000000401814c0100000004ac6c2e010000000401814c0100000004737338010000000356966a010000000200c0a6010000000155d5c4010000000657b763010000000356966a010000000155d5c4010000000155d5c401000000000000000,0x800080,5⟩,
  ⟨⟨[0,0,1,1,5,13,13],⟨[0,1],[]⟩⟩,[(6319,.height 4),(11375,.height 6),(28732,.vote 1 2),(34751,.vote 2 3),(7107,.vote 5 6),(5887,.both 1 2),(773,.nested 2 3),(5056,.nested 5 6)],0x10000000b1d41d2f100000009dd5d53e10000000c47cc8571000000086a1a32010000000c4279b5a100000007e5359b610000000a97f74e91000000070ff3b181000000086a2974910000000531d5030100000007100068f1000000043cc91401000000065b26e7910000000387f0b1010000000387fd68710000000169937a01000000065b3ce091000000038803008100000003880fb7f10000000169a220010000000387fd68710000000169937a0100000001699da661000000000000000,0x2200006,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,5,13,15],⟨[0,1],[]⟩⟩,[(5000,.height 4),(5000,.height 5),(5000,.height 6),(27771,.vote 1 2),(50014,.vote 2 3),(7215,.vote 5 6)],0x10000000b2d05e001000000097fde980100000007a30848010000000713fb30010000000a9df8c8010000000743aa38010000000625900801000000059682f001000000050775d801000000047868c00100000003e95ba801000000035a4e900100000003b9aca00100000002cb41780100000001ad274801000000011e1a300100000002cb417801000000011e1a3001000000011e1a3001000000000000000,0x6000080,5⟩,
  ⟨⟨[0,0,1,1,5,13,21,2],⟨[0,1],[]⟩⟩,[(6162,.height 5),(6162,.height 6),(6162,.height 7),(39921,.vote 1 2),(10968,.vote 5 6),(30626,.vote 6 7)],0x10000000fd6d03a010000000dc5ecb8010000000c65550c010000000bb50936010000000fd6d03a010000000bb50936010000000a54718a0100000009a425b4010000000b04bd60010000000a54718a0100000008f3d9de0100000008438e08010000000632aa860100000005825eb00100000004d212da010000000421c7040100000005f7e6940100000004974ee80100000004974ee80100000003717b2e010000000210e38201000000016097ac0100000008f3d9de0100000007934232010000000632aa86010000000632aa860100000004d212da0100000005825eb0010000000421c704010000000210e38201000000016097ac010000000210e38201000000016097ac01000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,3],⟨[0,1],[]⟩⟩,[(6482,.height 5),(6482,.height 6),(6482,.height 7),(36661,.vote 1 2),(9121,.vote 5 6),(27775,.vote 6 7),(6996,.both 1 2)],0x10000000e02e6e4610000000cad6a86a100000010c3d1b2c10000000c50acf6010000000f7156f3810000000addc8ce810000000e0d1f25a10000000a245234010000000f50ea86c10000000addc5ca010000000c9a37f9a100000008b16b080100000009854dd6c100000005cb9cb00100000007880edfa10000000458b584010000000832cd0e8100000004d457e80100000006c9b42741000000039f41ee0100000003da178a810000000172e72c0100000006285a40a1000000068510460100000005122c1e810000000512291a0100000005cb9cb0010000000458b58401000000022c5ac2010000000172e72c01000000022c5ac2010000000172e72c01000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,5],⟨[0,1],[]⟩⟩,[(13043,.height 5),(23477,.height 7),(14066,.vote 1 2),(15503,.vote 6 7),(23477,.wait 1 2 1),(10434,.nested 6 7)],0x1000000156105c00100000013ebdbf701000000235554f0a100000016d6296e8100000019a93b47c100000011018865010000001f39d2a0710000001276ae84810000001d485265b10000001276b0f5810000001a19f968a10000000e9398b24100000016b34022a10000000ba9434b81000000121b6760b100000008bef3630100000013909a517100000009b7c13c01000000115b09af210000000749d0ed010000000ad19f9b7100000002ea53920100000018285db6a10000000ca204ef81000000139084587100000009b7b3ce8100000013909129b100000009b7b63f81000000115afeb2a10000000749c7c5410000000d071dee41000000045f725e810000000ad19673b100000002ea4c3f010000000d07303dc1000000045f7d5b010000000ad19f9b7100000002ea53920100000005bd5f50c1000000000000000,0x40002,5⟩,
  ⟨⟨[0,0,1,1,5,13,21,7],⟨[0,1],[]⟩⟩,[(8053,.height 5),(8053,.height 6),(8053,.height 7),(27433,.vote 1 2),(9355,.vote 5 6),(22947,.vote 6 7),(16106,.both 1 2)],0x10000000e992c74310000000dd4a4dd51000000177f28a9610000000f4cc4df0100000011bd3a4ac10000000bcf5d504100000013ae3b6ed10000000c72068f01000000159dfb0dd10000000d7daca00100000011e16f90d10000000a91746f810000000e7f2d536100000007332f78010000000b94a607d10000000566639a010000000bf6e9d34100000005fffce4010000000a8234b7a1000000047ffdab01000000069086394100000001cccbde010000000819956701000000064cc9890100000007332f78010000000566639a0100000002b331cd0100000001cccbde0100000002b331cd0100000001cccbde01000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,9],⟨[0,1],[]⟩⟩,[(9123,.height 5),(9123,.height 6),(9123,.height 7),(34814,.vote 1 2),(5483,.vote 5 6),(22486,.vote 6 7),(9847,.both 1 2)],0x10000001358ed43410000001178533cf10000001798838f1100000010e47aa68100000014fce6d8210000000e8c02036100000013c6c348310000000d8702c301000000147bea6fe10000000e23e1740100000010b2bbc3910000000b1d6a83810000000d66671511000000082816c8010000000a99a9a731000000061e1116010000000c8bda4ea1000000072313ef0100000009a95ca41100000005190e3d0100000005809b6a31000000020a05b2010000000b89ef792100000007231056610000000b9eac8031000000072313ef010000000a94aaad9100000006045c4681000000074855ff11000000030f088b0100000005809b6a31000000020a05b20100000005809b6a31000000020a05b201000000025cdd0961000000000000000,0x8000000002,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,5,13,21,11],⟨[0,1],[]⟩⟩,[(6872,.height 5),(6872,.height 6),(6872,.height 7),(46382,.vote 1 2),(9027,.vote 5 6),(20492,.vote 6 7),(3483,.both 1 2)],0x100000010583b55e10000000e75607fd1000000105b930dd10000000d0e5c8801000000110ac894a10000000c51d460e10000000db77da8d10000000abca6c9010000000ed25afdd10000000b852478010000000bfba1bb5100000009317de58100000008ad7abdd10000000624e0400100000006ce0160d1000000049ba8300100000007edb098a10000000560443801000000061855cf3100000003d70c28010000000323c69be100000001893810010000000630d5c7e10000000560443801000000049ba83001000000024dd4180100000001893810010000000189381001000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,13,21,13],⟨[0,1],[]⟩⟩,[(10244,.height 5),(10244,.height 6),(10244,.height 7),(16099,.vote 1 2),(9914,.vote 5 6),(22767,.vote 6 7),(20488,.both 1 2)],0x1000000126771e981000000116d71ec010000001de3b7df8100000013766a0c010000001657f1b9010000000ecd1cb7010000001908ff26410000000f9c0766010000001b36d6c44100000010b7abb40100000016bed48e410000000d1c4b6d010000001270e2e7810000000928aa60010000000ebb3f7a4100000006de7fc80100000011826a110100000008039514010000000e3e3f7b8100000005b96a7c010000000901d4fe41000000024a2a98010000000fe054c64100000008039514010000000ebb3f7a4100000006de7fc8010000000aa3ea4901000000036f3fe4010000000901d4fe41000000024a2a98010000000901d4fe41000000024a2a980100000004ea7fcd01000000000000000,0x10000002,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,15],⟨[0,1],[]⟩⟩,[(7737,.height 5),(7737,.height 6),(7737,.height 7),(48387,.vote 1 2),(8109,.vote 5 6),(15861,.vote 6 7),(4431,.both 1 2)],0x100000012357e6a41000000102582ed710000001299a14f910000000eb3132b0100000012de7051210000000d890612610000000f97c80e210000000bdbdc2d01000000107fc825210000000cc3dc44010000000d548ec3110000000a0192f08100000009f40e819100000006eadbd80100000007d0677cf1000000053024e2010000000918fee621000000060d805d0100000007014218710000000452c9670100000003a840596100000001bab6f601000000060d805d01000000053024e201000000029812710100000001bab6f60100000001bab6f601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,13,21,21],⟨[0,1],[]⟩⟩,[(11319,.height 5),(11319,.height 6),(11319,.height 7),(22837,.vote 1 2),(11002,.vote 5 6),(9566,.vote 6 7),(22638,.both 1 2)],0x100000014573968210000001342fd4a810000002106af8121000000158144250100000018b18e0d41000000105c1a31c10000001ba98dadf10000001140bb98010000001daa13bbf100000012663ec1010000001921e003f10000000e7e8be70100000014604b2f210000000a1eb6a80100000010470030f1000000079708fe01000000118ad705f1000000086eed8c010000000fbce22221000000065332290100000009f3ce07f10000000287adaa0100000014604b2f210000000a1eb6a80100000010470030f1000000079708fe0100000009f3ce07f10000000287adaa010000000bc1c2ebc100000003cb847f0100000009f3ce07f10000000287adaa01000000056e90c2c1000000000000000,0x80d002006,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,23],⟨[0,1],[]⟩⟩,[(8960,.height 5),(8960,.height 6),(8960,.height 7),(41047,.vote 1 2),(10199,.vote 5 6),(9597,.vote 6 7),(12276,.both 1 2)],0x10000001261736d6100000010d97113a1000000181c9af2c10000001105e9000100000014b271ba810000000e491991810000001434521fa10000000dd2ddb501000000159d1f7f410000000ef6a96a01000000120ef67c810000000bb92b8f810000000e1920f2c10000000802c800010000000b2f4d604100000006021600010000000bf5324c8100000006acfc00010000000a1cbad9410000000501bd000100000005f31c4c810000000200b200010000000802c8000100000006021600010000000200b2000100000003010b00010000000200b20001000000000000000,0x10100082,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,29],⟨[0,1],[]⟩⟩,[(10558,.height 5),(10558,.height 6),(10558,.height 7),(35948,.vote 1 2),(10009,.vote 5 6),(7653,.vote 6 7),(14715,.both 1 2)],0x10000001590740ce100000013ca3226d10000001c8079e1d1000000140f22ba01000000181ecd60a1000000108ea0a8e100000017e1f5b0d100000010108a0f0100000019eb2d78c100000010ec886b0100000015222b98510000000d7a352c8100000010b3ceddd1000000097088d0010000000d435bc6d10000000714669c010000000fe9da0241000000084277b6010000000c603ad3d100000005e6558201000000075d0644d1000000025c2234010000000d435bc6d10000000714669c01000000075d0644d1000000025c223401000000075d0644d1000000025c2234010000000387e2cfe1000000000000000,0xd00406,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,31],⟨[0,1],[]⟩⟩,[(8968,.height 5),(8968,.height 6),(8968,.height 7),(56017,.vote 1 2),(6530,.vote 5 6),(6836,.vote 6 7),(3713,.both 1 2)],0x1000000155891bdc100000012c8e09a9100000014e3d4ab3100000010cbefb10100000015cc5ef2e10000000fa9ae1ba1000000111998cae10000000d6ccb560100000011a47926110000000e011908c10000000e58c479110000000b1e00a9010000000afbdfdbe100000008049cc001000000087c2d7c9100000006037590010000000a112dd3e1000000070409280100000007b89920910000000502e1f80100000003e5ce11a10000000201273001000000060375900100000002012730010000000201273001000000000000000,0x2,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,5,13,21,45],⟨[0,1],[]⟩⟩,[(12143,.height 6),(12143,.height 7),(47292,.vote 1 2),(17111,.vote 2 3),(11311,.both 1 2)],0x10000000f4cc02c310000000df1517c6100000013e759bb910000000d9223e20100000011eee5a9210000000c22198061000000128befbe910000000bc2ebe6010000001048ec1cf10000000adb4fe8010000000eed821ff1000000090c17ec010000000eed821ff1000000090c17ec010000000c36abcc9100000006c911f1010000000adb468261000000056da7f401000000090c09d39100000004123df70100000006c90631f100000002b6d3fa01000000090c09d39100000004123df70100000006c90631f100000002b6d3fa0100000002b6ca9461000000000000000,0x2000006,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,47],⟨[0,1],[]⟩⟩,[(11737,.height 6),(11737,.height 7),(72157,.vote 1 2),(4369,.vote 6 7)],0x1000000125d2cfa010000000fbd9444010000000e6dc7e9010000000d1dfb8e0100000013acf955010000000e6dc7e9010000000d1dfb8e010000000bce2f33010000000bce2f33010000000a7e62d8010000000a7e62d801000000092e967d010000000bce2f330100000009b8a6ba01000000092e967d01000000074a7d0b81000000068efdc701000000053f316c01000000053f316c0100000003ef65110100000003ef651101000000029f98b60100000003ef651101000000029f98b601000000000000000,0x20006,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,61],⟨[0,1],[]⟩⟩,[(14699,.height 6),(14699,.height 7),(56767,.vote 1 2),(13835,.both 1 2)],0x1000000127935c6f100000010d90ac1e100000018251127d1000000106d6aea0100000015e6ee47a10000000ee06453e100000016808676d10000000e74c47c0100000013c16f79d10000000d24558801000000121ce4c8d10000000af39c9c01000000135cac79810000000b7fcad7010000000ed5ff3cd10000000836b575010000000d2d14dfe100000006922ac4010000000b00bb9fd100000004eda013010000000841a4a2d100000003491562010000000841a4a2d100000003491562010000000351d4b9e1000000000000000,0x400006,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,63],⟨[0,1],[]⟩⟩,[(13491,.height 6),(13491,.height 7),(73018,.vote 1 2)],0x1000000151bba7e010000001217c46c010000001095c963010000000f13ce5a0100000016508352010000001048972e010000000f13ce5a010000000d44a11c010000000d91d351010000000c0fd848010000000c0fd848010000000a0d343c010000000d44a11c010000000a8ddd3f010000000a0d343c010000000789e72d010000000789e72d010000000607ec24010000000607ec24010000000485f11b010000000485f11b010000000303f612010000000303f61201000000000000000,0x6,6⟩,
  ⟨⟨[0,0,1,1,5,13,21,85],⟨[0,1],[]⟩⟩,[(16876,.height 5),(32601,.height 7),(13412,.vote 1 2),(4215,.vote 5 6),(24592,.wait 1 2 1),(294,.successor 4),(8010,.both 5 6)],0x10000001e214d7e410000001b59564f410000002a6a579fa10000001cbd5ce34100000022c0769941000000172d5fdf4100000022f6941e71000000173e3f386100000027a27b5b4100000019f57b3cc1000000202eb277f10000001476582fc1000000178fba84210000000bfca3ca21000000145dab00a10000000934b1fd4100000021608fa8a100000015374520810000001c7d6ab3610000001039e677d1000000109fc09681000000074971b601000000134dd719810000000868d38c210000000ea20ac75100000005b1ad10410000000603285c01000000000000000,0x40000002,5⟩,
  ⟨⟨[0,0,1,1,5,13,21,87],⟨[0,1],[]⟩⟩,[(19022,.height 5),(26405,.height 7),(23361,.vote 1 2),(4673,.vote 5 6),(1846,.both 1 2),(20732,.wait 1 2 1),(136,.successor 3),(136,.successor 4),(3691,.both 5 6)],0x10000001b3d9a6bb100000018b7a93291000000267502845100000019ef052fe10000001f71e3622100000014d383b7a10000001f8bd5923100000014d38a80d100000023e72a1001000000176131f1a10000001cfe0253f10000001245bc78a1000000153b1cf7b10000000a9ca9faf100000011b330b341000000080ee65ee10000001daf9769b1000000123749a54100000018e93376b10000000dc2dea5d10000000e5d522dc100000005e6e7fe0100000007a92002f1000000051b63b9e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,13,21,93],⟨[0,1],[]⟩⟩,[(17138,.height 5),(32241,.height 7),(14331,.vote 1 2),(4322,.vote 5 6),(24281,.wait 1 2 1),(273,.successor 4),(7415,.both 5 6)],0x10000001e384ac2610000001b6a3b84610000002a490d78910000001cb9ea936100000022c8bcb321000000173cecd76100000022ddb01911000000173cf42f11000000277ad2600100000019ebb6c921000000200f7c4ed1000000146ec7b32100000017908709710000000c04a887b10000001440e8849100000009368aa86100000024af5e0db1000000164e8074810000001c20fc40b10000001005347e31000000106dac0f310000000734d846010000000e6ec3de61000000059c1e856100000005efb15fc1000000000000000,0x40000002,5⟩,
  ⟨⟨[0,0,1,1,5,13,21,95],⟨[0,1],[]⟩⟩,[(19666,.height 5),(26455,.height 7),(22320,.vote 1 2),(5228,.vote 5 6),(22876,.wait 1 2 1),(122,.successor 4),(3333,.both 5 6)],0x10000001b9f28ed2100000019061d762100000026fdb253510000001a480992210000001feded8d21000000152414ce2100000020073e5e71000000152405fa310000002464d1e8a100000017af2202610000001d6e56ceb1000000128b1745610000001589bfdf110000000abff5c61100000011eba1cb610000000826f8c72100000020465e52810000001362a114910000001928ab6db10000000de2bf6ba10000000e7668700100000005e9c46a01000000053207ec21000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,1,5,13,21,125],⟨[0,1],[]⟩⟩,[(12419,.height 0),(35555,.height 7),(18172,.vote 1 2),(23136,.both 1 2),(10718,.successor 2)],0x10000001a32f66201000000176c53bf010000001ff3263f0100000014d8cf25010000001f59e24a01000000143f83ec010000001c933c23010000001178e50901000000215dd00b0100000013de2efd010000001c96e597c10000000fe4f264010000001c96e597c10000000fe4f2640100000016e599fb010000000bebb5cb010000001c96e597c10000000fe4f2640100000016e599fb010000000bebb5cb0100000010df89518100000007f2793201000000058d27dc01000000000000000,0x2,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,5,13,21,127],⟨[0,1],[]⟩⟩,[(36523,.height 7),(63477,.vote 1 2)],0x100000020a77388010000001c928517010000001c92851701000000187d96a60100000020a7738801000000187d96a601000000187d96a6010000001468a83501000000187d96a6010000001468a835010000001468a835010000001053b9c4010000001468a835010000001053b9c4010000001053b9c4010000000c3ecb53010000001468a835010000001053b9c4010000001053b9c4010000000c3ecb53010000000c3ecb53010000000829dce201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,13,23,2],⟨[0,1],[]⟩⟩,[(170,.height 5),(15824,.height 7),(33551,.vote 1 2),(1892,.vote 5 6),(26854,.vote 6 7),(5839,.both 1 2),(216,.successor 3),(216,.successor 4),(5885,.both 5 6),(9552,.nested 6 7)],0x10000000d363ed6210000000be1d880510000000e97ef1a110000000b4c4785e10000000d8e854d0100000009d69504410000000c106230f10000000916f4f8710000000c535a8661000000094d16647100000009fd2598e10000000753908fd10000000811afa701000000059b7a09910000000660c849f10000000434a25f2100000004ac347dc100000003812f36e10000000166e3000100000006bdfaab61000000061d05d591000000064ec39a2100000004ee7a844100000004e24bf87100000005186d647100000003d2590fd1000000021a4289910000000166dc5f21000000021a4289910000000166dc5f21000000000000000,0x120000000009000000000,5⟩,
  ⟨⟨[0,0,1,1,5,13,23,3],⟨[0,1],[]⟩⟩,[(6450,.height 5),(11610,.height 7),(32418,.vote 1 2),(11607,.vote 5 6),(25792,.vote 6 7),(6962,.both 1 2),(5160,.nested 6 7)],0x10000000da753e8f10000000c9d5bd391000000103ff59de10000000c411c96010000000f13fc11c10000000ad005df410000000d9f2309910000000a1780f4010000000ecee331e10000000ad00a2a010000000c0a57772100000008a66e880100000008efa72a9100000005c449b00100000007261f5541000000045337440100000004ce3d6801000000039aae0e010000000171126c01000000062088ed91000000067cd2e601000000050bbc2f41000000050bc07a0100000005c449b001000000045337440100000002299ba2010000000171126c0100000002299ba2010000000171126c01000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,13,23,5],⟨[0,1],[]⟩⟩,[(11211,.height 5),(20179,.height 7),(19835,.vote 1 2),(19628,.vote 6 7),(20179,.wait 1 2 1),(8968,.nested 6 7)],0x100000012603f1c01000000111f7f4b010000001d8de7289100000013a0f2b801000000160e7488410000000e9dffa9010000001a32caf1010000000fdeb82701000000188ff1b9410000000fdebd090100000015a02b99210000000c876bda8100000012b2136a910000000a05e88f010000000ef4ddcc410000000784704001000000085a541c010000000643bf150100000002817fa20100000013f2d33b910000000adbb4010100000010d0e50b11000000085a39410100000010359d9d41000000085a3e23010000000e1bacb3210000000643acc5810000000b2d94849100000003c2297a0100000008b11eb741000000028170fc0100000003c23f730100000002817fa201000000000000000,0x2400002800002,6⟩,
  ⟨⟨[0,0,1,1,5,13,23,7],⟨[0,1],[]⟩⟩,[(7300,.height 5),(13140,.height 7),(31998,.vote 1 2),(10169,.vote 5 6),(18414,.vote 6 7),(13140,.both 1 2),(5840,.nested 6 7)],0x10000000d371f3c610000000c81e618a10000001448df44c10000000dde878c010000000fd27c5d810000000ad25fac8100000010fe997aa10000000b6bf728010000001241428a810000000c3cd1f4010000000ec4a0a64100000009ca4190010000000bb10b4ca10000000686d66001000000095a6f708100000004e520c80100000005705d5001000000041445fc0100000001a1b598010000000757b12c0100000005b5fb94010000000686d6600100000004e520c801000000027290640100000001a1b59801000000027290640100000001a1b59801000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,13,23,9],⟨[0,1],[]⟩⟩,[(7633,.height 5),(7633,.height 6),(7633,.height 7),(57260,.vote 1 2),(1039,.vote 5 6),(18801,.vote 6 7)],0x100000012a33dfd01000000101418b4010000000febbc6d810000000d89e7ba810000001299555e010000000d7b0acc010000000d189e43810000000aebe583010000000d89e7ba810000000b099f60010000000aebe5830100000008b46869810000000887d19e0100000006d30e180100000006d30e1801000000051e4a920100000005f8ac55010000000443e8cf0100000001b4c386010000000aebe5830100000007825e770100000006d30e180100000005cd9af10100000005cd9af10100000004707f9a810000000369870c01000000028f254901000000028f25490100000001b4c3860100000001b4c38601000000000000000,0x1400a00001802,5⟩,
  ⟨⟨[0,0,1,1,5,13,23,11],⟨[0,1],[]⟩⟩,[(5762,.height 5),(5762,.height 6),(5762,.height 7),(51852,.vote 1 2),(4679,.vote 2 3),(9617,.vote 5 6),(16566,.vote 6 7)],0x10000000f986671810000000da9d7ff810000000c3c30d2010000000af27c86010000000ecf996a010000000af27c86010000000a4da260010000000903ee14010000000af27c860100000009a8c83a010000000903ee140100000007ba39c8010000000670857c010000000526d130010000000526d1300100000003dd1ce4010000000481f70a01000000033842be010000000149b44c0100000005cbab56010000000481f70a0100000003dd1ce40100000001ee8e72010000000149b44c010000000149b44c01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,13,23,13],⟨[0,1],[]⟩⟩,[(8334,.height 5),(8334,.height 6),(8334,.height 7),(57625,.vote 1 2),(15772,.vote 6 7),(1600,.both 1 2)],0x1000000139a0c1e0100000010ffe0140100000011dacdfa010000000e9785f20100000013e6c8a6010000000e42b31a010000000ec17452010000000bcc35d4010000000f1a90d2010000000bcc35d4010000000c3edf5801000000095060640100000009cb3a9601000000077380500100000007d5c878010000000596a03c01000000068510460100000004a830320100000001dce01401000000083c640c01000000063595980100000006a83f1c0100000004a830320100000004349a5a0100000002cb501e01000000032d98460100000001dce0140100000001dce01401000000000000000,0x2050050001802,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,5,13,23,15],⟨[0,1],[]⟩⟩,[(6510,.height 5),(6510,.height 6),(6510,.height 7),(56811,.vote 1 2),(9181,.vote 5 6),(14478,.vote 6 7)],0x100000010bbcf46010000000e8d0d48010000000dd2cc9e010000000c5e4b4a0100000010bbcf46010000000c5e4b4a010000000ba40aa0010000000a2f894c010000000c5e4b4a010000000ae9c9f6010000000a2f894c0100000008bb07f801000000074686a40100000005d205500100000005d2055001000000045d83fc010000000517c4a60100000003a343520100000001748154010000000517c4a601000000045d83fc01000000022ec1fe0100000001748154010000000174815401000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,13,23,21],⟨[0,1],[]⟩⟩,[(8874,.height 5),(15973,.height 7),(35479,.vote 1 2),(8974,.vote 5 6),(10306,.vote 6 7),(13294,.both 1 2),(7099,.nested 6 7)],0x10000001062a4b6510000000f341092b100000017194eb7610000000fde28b841000000131af57a810000000d1d618301000000135bf6f8b10000000d1747db41000000154b74cec10000000e916111c100000011495355210000000b6bf9e7210000000d68a703d100000007898621410000000b1face48100000005f34f0a81000000069c94c80100000004f56f960100000001fbc63c010000000e5a3efcc100000007ef0fc8410000000b5600a12100000005f34b6101000000062a3d4e8100000001fbc2928100000002f9a95a0100000001fbc63c01000000000000000,0x400002,6⟩,
  ⟨⟨[0,0,1,1,5,13,23,23],⟨[0,1],[]⟩⟩,[(7536,.height 5),(7536,.height 6),(7536,.height 7),(63301,.vote 1 2),(8640,.vote 5 6),(5451,.vote 6 7)],0x1000000135ef4300100000010d8224001000000100086f0010000000e515050010000001336abb0010000000e2907d0010000000d79b500010000000ba235e0010000000e515050010000000c63dbd9810000000ba235e00100000009dedb0001000000086c11200100000006bcda800100000006bcda8001000000050da3e001000000059d60c001000000043608900100000001af36a00100000006bcda8001000000050da3e00100000001af36a0010000000286d1f00100000001af36a001000000000000000,0x1010022,6⟩,
  ⟨⟨[0,0,1,1,5,13,23,29],⟨[0,1],[]⟩⟩,[(8386,.height 5),(8386,.height 6),(8386,.height 7),(62951,.vote 1 2),(7397,.vote 5 6),(4098,.vote 6 7),(396,.both 1 2)],0x10000001511ffc461000000124e62a42100000011739e06410000000faa3a58e100000014febd4ee10000000f5bdb33e10000000e77b04e810000000ca112ee610000000ec7a9f0810000000d13d45f610000000bebb9acc10000000a5ca3ed810000000934704481000000073f58430100000007465ef2c1000000055f7e7701000000068f7a4a0100000004afa07e0100000001dfd9cc0100000006c0209101000000059f8d640100000002e819d58100000001dfd9cc0100000001dfd9cc01000000000000000,0x40402,5⟩,
  ⟨⟨[0,0,1,1,5,13,23,31],⟨[0,1],[]⟩⟩,[(7492,.height 5),(7492,.height 6),(7492,.height 7),(61974,.vote 1 2),(8834,.vote 5 6),(6715,.vote 6 7)],0x1000000134200140100000010bef4f0010000000fe89be4010000000e3be9cc010000001320f22a010000000e1adbe2010000000d6590c0010000000b97d0be010000000e3be9cc010000000c889cb9610000000b97d0be0100000009da97b101000000085f7a780100000006b2c8600100000006b2c86001000000050616480100000005dc6f5401000000042fbd3c0100000001acb21801000000050616480100000001acb2180100000001acb21801000000000000000,0x8002,5⟩,
  ⟨⟨[0,0,1,1,5,13,23,45],⟨[0,1],[]⟩⟩,[(9924,.height 6),(9924,.height 7),(70744,.vote 1 2),(9407,.vote 2 3)],0x10000000f86fda8010000000d4f2290010000000d4f2290010000000b17477801000000104446b0010000000bd49080010000000b17477801000000099cb568010000000b1747780100000008df6c6001000000099cb568010000000764da500100000008df6c60010000000764da50010000000764da5001000000058ba3bc01000000046fb630010000000353c8a4010000000237db1801000000046fb630010000000353c8a4010000000353c8a4010000000237db1801000000000000000,0x42000006,6⟩,
  ⟨⟨[0,0,1,1,5,13,23,47],⟨[0,1],[]⟩⟩,[(8400,.height 6),(8400,.height 7),(47813,.vote 1 2),(32565,.vote 2 3),(2822,.vote 5 6)],0x10000000e16c6f6010000000c362016010000000c12561db10000000a241625010000000ded2639010000000a2bd879010000000a35c7cec1000000084b3199010000000a398302010000000837cbc70100000008734f9e010000000692e932010000000842de400100000006422c4001000000069248100100000004b1a1300100000003c14dc00100000002d0fa500100000001e0a6e00100000002d0fa500100000001e0a6e001000000000000000,0x2000002,6⟩,
  ⟨⟨[0,0,1,1,5,13,23,61],⟨[0,1],[]⟩⟩,[(11357,.height 6),(11357,.height 7),(77287,.vote 1 2)],0x100000011c4f822010000000f3b1dd4010000000f3b1dd4010000000cb143860100000012c8e90e010000000db53472010000000da4f563410000000b2b5a24010000000cb14386010000000a276938010000000b0007520100000008762d04010000000b2b5a240100000008e27c110100000008762d04010000000658a1c3010000000513b49c0100000003cec775010000000289da4e0100000003cec775010000000289da4e01000000000000000,0x20006,6⟩,
  ⟨⟨[0,0,1,1,5,13,23,63],⟨[0,1],[]⟩⟩,[(10040,.height 6),(10351,.height 7),(74881,.vote 1 2),(4728,.vote 2 3)],0x1000000100588ad010000000dbe2488010000000dbe2488010000000b76c0630100000010dedfd6010000000c50178c010000000c604079910000000a08b367010000000b76c06301000000092f5c3e010000000a08b36701000000079b9a6d010000000a4142a68100000007f9de818100000007f9de818100000005b27a5c8100000004a093f40100000003786ef701000000025049fa01000000023e7e5001000000000000000,0x400006,6⟩,
  ⟨⟨[0,0,1,1,5,13,23,87],⟨[0,1],[]⟩⟩,[(13285,.height 5),(19132,.height 7),(37629,.vote 1 2),(10715,.vote 5 6),(1462,.both 1 2),(14639,.wait 1 2 1),(107,.successor 3),(107,.successor 4),(2923,.both 5 6)],0x1000000137c293cb100000011af7e03910000001b7b9c4f31000000128c92dee1000000167ab5ce610000000ee70c4ea1000000168cc169c10000000ee70471d100000019967c851100000010b9dd8aa100000014aaae3cb10000000d1448f5a10000000e5515da71000000079bcef7f10000000b7d9719f100000005c9072be10000000d19a80a4100000009e76d58510000000446bde80100000005785a0af100000003a59991e1000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,1,5,13,23,95],⟨[0,1],[]⟩⟩,[(12922,.height 5),(19557,.height 7),(42769,.vote 1 2),(5315,.vote 5 6),(16060,.wait 1 2 1),(120,.successor 4),(3257,.both 5 6)],0x1000000139ad428a100000011c513cfa10000001b96167a9100000012a5b240a100000016a087f3a10000000f07de88a100000016b0f9e6510000000f07e162f100000019abac6d3100000010cfd8b1e100000014ca00fd510000000d320c4ce10000000e6ba5f59100000007b0da4a510000000b9047635100000005db0e25a10000000e04b9fef10000000a0d290e41000000045f0f7e0100000003ab77c0a1000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,13,23,127],⟨[0,1],[]⟩⟩,[(28661,.height 7),(71339,.vote 1 2)],0x1000000199ffb7801000000166bfc0901000000166bfc09010000001337fc9a01000000199ffb78010000001337fc9a010000001337fc9a010000001003fd2b010000001337fc9a010000001003fd2b010000001003fd2b010000000ccffdbc010000001003fd2b010000000ccffdbc010000000ccffdbc01000000099bfe4d010000000ccffdbc01000000099bfe4d010000000667fede01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,5,13,29],⟨[0,1],[]⟩⟩,[(6761,.height 5),(6761,.height 6),(22095,.vote 1 2),(51740,.vote 2 3),(6345,.vote 5 6),(6298,.both 1 2)],0x100000009463042210000000884c081410000000a53961f6100000006cce7630100000008b9ba1dc1000000057f045541000000084fc3b251000000054a094d010000000992271461000000060b785801000000078e54a75100000004889a420100000005098cd26100000002444d210100000003c72970510000000182de160100000003c72970510000000182de16010000000182dcaa41000000000000000,0x102006,6⟩,
  ⟨⟨[0,0,1,1,5,13,31],⟨[0,1],[]⟩⟩,[(6235,.height 5),(6235,.height 6),(37572,.vote 1 2),(44086,.vote 2 3),(5871,.vote 5 6)],0x10000000a73c58f01000000090f008d0100000006f7d90a010000000645768901000000090f008d010000000645768901000000059314080100000004e0b187010000000645768901000000059314080100000004e0b18701000000042e4f060100000002c98a0401000000021727830100000002172783010000000164c502010000000164c50201000000000000000,0x81006,6⟩,
  ⟨⟨[0,0,1,1,5,13,45],⟨[0,1],[]⟩⟩,[(32383,.height 6),(17222,.vote 1 2),(17427,.vote 4 5),(584,.successor 0),(15899,.both 1 2),(584,.successor 3),(15899,.both 4 5)],0x100000012f1c4fcd1000000111a2cc9c10000001899f44fa100000010f8b68dd100000016b1c215610000000f1078c7a100000016b1b36f610000000f107174a100000010f8b68dd1000000095775b1f10000000effaf8801000000076f2826e1000000164d4c82a10000000dd0fb19510000000dd0fb1951000000073cf85a0100000009898951b100000003d09d53e100000003d09d53e1000000000000000,0x9000000,5⟩,
  ⟨⟨[0,0,1,1,5,13,47],⟨[0,1],[]⟩⟩,[(29655,.height 6),(25000,.vote 1 2),(14825,.vote 4 5),(13778,.both 1 2),(1013,.successor 3),(14791,.both 4 5),(938,.successor 5)],0x100000011a185220100000010153b0ea1000000166ca5e6710000000fa15a4e1100000014b5cf13810000000ddb02150100000014a64e0a310000000ddb08c1210000000f6320c7f100000008884f24b10000000d61dca84100000006c20a366100000014f2bfd6310000000c75b15fb10000000cef212a41000000066b332e01000000038c8deb61000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,1,5,13,61],⟨[0,1],[]⟩⟩,[(9456,.height 0),(21696,.height 6),(19247,.vote 1 2),(17873,.vote 2 3),(15024,.both 1 2),(11136,.nested 2 3),(5568,.successor 3)],0x10000000f0ab72f010000000d3d4c1e01000000110d3fde0100000009d78800010000001127d47a0100000009f218be010000000f5a5fbe010000000824a7e0010000000f0ab91e0100000007d50140010000000cd898cd0100000006079440010000000e4c4d0d0100000007462ec0010000000a9166f58100000004d9748001000000039addde01000000000000000,0x2002,5⟩,
  ⟨⟨[0,0,1,1,5,13,63],⟨[0,1],[]⟩⟩,[(24450,.height 6),(62755,.vote 1 2),(12795,.vote 2 3)],0x100000014d7ec1801000000121c66f20100000010651ee4010000000da999be010000001320a40a010000000da999be010000000da999be010000000aee1498010000000da999be010000000aee1498010000000aee14980100000008328f72010000000aee14980100000008328f720100000008328f720100000005770a4c01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,2],⟨[0,1],[]⟩⟩,[(9092,.height 6),(27360,.vote 1 2),(37452,.vote 2 3),(17113,.vote 5 6),(109,.successor 3),(2971,.both 4 5),(5494,.nested 5 6),(409,.slope 4 5)],0x100000007f1908e6100000006c94348e1000000059e2c752100000005044990910000000705e7d5910000000503e4eb91000000049a0b141100000003e81667f1000000039fe044b10000000337660d7100000002dc551071000000026992a8e10000000202b9715100000000cde1140100000004531bb4610000000391bef8e1000000029aa65491000000029a41af9100000001e563b5f10000000134b35b7100000000cdd080e100000000cde679e1000000000000000,0x400000,6⟩,
  ⟨⟨[0,0,1,1,5,15,3],⟨[0,1],[]⟩⟩,[(9073,.height 6),(26429,.vote 1 2),(39104,.vote 2 3),(16414,.vote 5 6),(94,.successor 3),(2559,.both 4 5),(5497,.nested 5 6),(829,.slope 4 5)],0x1000000079a4f0d2100000006c0bc32e100000005865d5d8100000004e88a7f9100000006e3234a3100000004e15af83100000004803fe3d100000003c3e8acd1000000039a439251000000033297597100000002d932d3f10000000265f003e100000001ff8e9d7100000000cc9ed001000000038e40f2e10000000282ae0f91000000027b7e883100000001c45ba4d100000001330a517100000000ccb263e100000000cca01461000000000000000,0x100000000010000,6⟩,
  ⟨⟨[0,0,1,1,5,15,5],⟨[0,1],[]⟩⟩,[(9857,.height 6),(30168,.vote 1 2),(33992,.vote 2 3),(16225,.vote 5 6),(108,.both 1 2),(58,.successor 3),(3625,.both 4 5),(5966,.nested 5 6)],0x1000000081374a66100000006fe6bc92100000006ae7c17e10000000587cebf31000000076e4cb331000000053cb01a310000000587cdaff10000000463faccd100000004641a9fb1000000037ed721d1000000037ed6395100000002a4838fa1000000022ca4afc100000000dea51201000000038c16f2d100000002ebdf893100000002ebde79f100000002375e1fd100000001c82b69b100000001523a74d10000000152398c5100000000e7396ba100000000deab7aa1000000000000000,0x1001000000002,6⟩,
  ⟨⟨[0,0,1,1,5,15,7],⟨[0,1],[]⟩⟩,[(6910,.height 6),(21222,.vote 1 2),(43409,.vote 2 3),(614,.vote 4 5),(26007,.vote 5 6),(25,.successor 3),(689,.both 4 5),(1123,.nested 5 6)],0x10000000695fbaf4100000005d100704100000004ff465fb100000004442d864100000005b8513a21000000042e5abc210000000431408dc100000003744d9501000000042148cb31000000037b593d9100000003686c451100000002c0a29821000000019fc7b141000000014b228201000000009429beb1000000007f0dbfe1000000003f82f891000000002a5d9421000000002a5297a1000000000000000,0x2d9800300c1c00a600403d9820c24008000200002,7⟩,
  ⟨⟨[0,0,1,1,5,15,9],⟨[0,1],[]⟩⟩,[(4359,.height 4),(14055,.height 6),(10109,.vote 1 2),(47739,.vote 2 3),(2377,.vote 5 6),(6747,.both 1 2),(4920,.gap 1 3),(7308,.nested 5 6),(2388,.slope 4 5)],0x100000007fe87a771000000074baf43610000000bb6d139d1000000070fb919810000000bb8f6b501000000071e304d310000000beb74af3100000006848173810000000865359361000000042b2d058100000008badcd531000000042b2d058100000003c52a85010000000182110201000000078d25f0a10000000336bd28e1000000076aa067e1000000031a5cef0100000004fb110ee100000001821102010000000182110201000000000000000,0x18400300,6⟩,
  ⟨⟨[0,0,1,1,5,15,11],⟨[0,1],[]⟩⟩,[(4791,.height 4),(9425,.height 6),(33806,.vote 1 2),(38171,.vote 2 3),(5155,.vote 5 6),(4018,.nested 2 3),(4326,.nested 5 6),(308,.slope 4 5)],0x1000000096ffda70100000007f601bc81000000067e361f8100000005b2d993810000000cbebb66410000000871e56f4100000006e106c101000000059cd76bc10000000436ad5b81000000036b50cf8100000004513a3b81000000036b54790100000002d96af5010000000123c46201000000050698494100000002c36c76c10000000123cbb5010000000123c46201000000000000000,0x200018002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,5,15,13],⟨[0,1],[]⟩⟩,[(4533,.height 4),(9493,.height 6),(26699,.vote 1 2),(49729,.vote 2 3),(4585,.vote 5 6),(4447,.nested 5 6),(513,.slope 4 5)],0x10000000a8873234100000008f729a541000000082bc600d100000006c1f236010000000a1303f76100000006f070fb61000000070c29d841000000057ef630a100000005542000e100000004434d2b410000000482ea91c1000000036230628100000002d1d60a010000000120bc040100000003a9f5cc4100000002ad2026a100000001b11487c10000000120b85a810000000120bc0401000000000000000,0x800040,5⟩,
  ⟨⟨[0,0,1,1,5,15,15],⟨[0,1],[]⟩⟩,[(1755,.height 4),(9223,.height 6),(26408,.vote 1 2),(50664,.vote 2 3),(4482,.vote 5 6),(5136,.nested 5 6),(2333,.slope 4 5)],0x100000008464d2801000000070c37e20100000006080d198100000004cdf7d3810000000742225f8100000004cdf7d38100000004cdf7d38100000003b89ed981000000042317ee01000000035df81001000000035df8100100000002bd947e010000000248b8b88100000000e9dc2a01000000016ff4c70100000000e9dc2a0100000000e9ead001000000000000000,0x20020002,6⟩,
  ⟨⟨[0,0,1,1,5,15,21,2],⟨[0,1],[]⟩⟩,[(4920,.height 5),(9378,.height 7),(40882,.vote 1 2),(7592,.vote 5 6),(32309,.vote 6 7),(4920,.wait 6 7 7)],0x10000000ca563ae010000000aff1de7010000000ade1ba8810000000958d820010000000c8afb7c010000000958d82001000000093e6fee0100000007b292590100000009c4990981000000083f5581010000000824ed4f0100000006990fba01000000046606cb01000000034c842c0100000004b6f5a30100000003aa5f4d0100000003bee0fa8100000002bfc68d8100000001197eee010000000725e90801000000060c62b80100000004f2dc680100000004f2dc680100000003d95618010000000466194001000000034c92f00100000001a6497801000000011986500100000001a64978010000000119865001000000000000000,0x1000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,15,21,3],⟨[0,1],[]⟩⟩,[(5015,.height 5),(9560,.height 7),(44882,.vote 1 2),(6563,.vote 5 6),(28963,.vote 6 7),(5015,.wait 6 7 7)],0x10000000cc93f18010000000b35b5f8210000000b14108f510000000987421e010000000cc5b259e10000000983b55fe1000000096c5763c100000007d54185c100000009f517aa3100000008684938e1000000084d5e7ea100000006b483bf21000000047be68fa1000000035cedaa8100000004ce6011a100000003bc91fd6100000003d17c67b100000002cd6e3cd1000000011efbe041000000062a488701000000050b529d01000000050b529d0100000003ec5cb301000000047bd7a801000000035ce1be0100000001ae70df01000000011ef5ea0100000001ae70df01000000011ef5ea01000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,15,21,5],⟨[0,1],[]⟩⟩,[(10652,.height 5),(19174,.height 7),(16678,.vote 1 2),(6404,.vote 5 6),(19396,.vote 6 7),(19174,.wait 1 2 1),(8522,.nested 6 7)],0x1000000122d03e00100000010fc424c010000001dab4b87a100000013b967b48100000015ac50f6810000000e9abf240100000018ecff77810000000fcb8461810000001a0fe6fae10000001082ba3c8100000015facb58c10000000cfa6d61c10000000986179c81000000072490cb010000000ffa7fbf2100000007efb530010000000d67c64c4100000005f3c7e401000000026183280100000012f47d53a10000000ab6e42d010000000f66f2d78100000008555d5b8100000011c3b81621000000095e30c4810000000e362d9a010000000706a57dc100000003924fb88100000002618a7b010000000a9f18a521000000039244bc0100000008425366810000000261832801000000000000000,0x20000000002,6⟩,
  ⟨⟨[0,0,1,1,5,15,21,7],⟨[0,1],[]⟩⟩,[(6179,.height 5),(6179,.height 6),(6179,.height 7),(54147,.vote 1 2),(5782,.vote 5 6),(21535,.vote 6 7)],0x10000000fd2db0b010000000dc08200010000000dcfa6f4010000000bbd4de9010000000f9bb6d5010000000b7704bf010000000bbd4de9010000000964abb4010000000bfc23b9c10000000a0a1856010000000a0a18560100000007dff66d01000000058642c8010000000424b216010000000613afdc01000000049a8cfc0100000004d57a6f010000000373e9bd01000000016190b20100000006370b210100000004d57a6f01000000058642c8010000000424b216010000000212590b01000000016190b2010000000212590b01000000016190b201000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,21,9],⟨[0,1],[]⟩⟩,[(6748,.height 5),(6748,.height 6),(6748,.height 7),(54815,.vote 1 2),(4766,.vote 5 6),(20176,.vote 6 7)],0x1000000110cd094010000000ec9a118010000000ee915d4010000000c9d2b7b0100000010df5cd6010000000c58fdde010000000c9d2b7b010000000a15ce62010000000cb2fea3810000000a9e299c010000000a9e299c010000000857271f0100000006087ea00100000004865ef80100000006a2f1b00100000005476ecc01000000050714300100000003c54f240100000001821fa80100000009cdcdc40100000006c98e740100000006c98e740100000005476ecc0100000006087ea00100000004865ef80100000002432f7c0100000001821fa80100000002432f7c0100000001821fa801000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,21,11],⟨[0,1],[]⟩⟩,[(5171,.height 5),(5171,.height 6),(5171,.height 7),(48641,.vote 1 2),(14696,.vote 2 3),(6449,.vote 5 6),(14702,.vote 6 7)],0x10000000ee0476f010000000d2472d4010000000b8edeb40100000009d30a19010000000d3df3260100000009c649f00100000009d30a1901000000080a7555010000000a66fba20100000008ab27070100000008ab27070100000006dc322e81000000049f8c48010000000377a9360100000005337dd101000000040b9abf01000000040b9abf0100000002e3b7ad010000000127e3120100000005337dd101000000040b9abf010000000377a9360100000001bbd49b010000000127e312010000000127e31201000000000000000,0x2,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,5,15,21,13],⟨[0,1],[]⟩⟩,[(7411,.height 5),(7411,.height 6),(7411,.height 7),(58699,.vote 1 2),(3634,.vote 5 6),(15435,.vote 6 7)],0x1000000127c9e4b01000000100086f0010000000ff60ccf010000000d95c39e010000001259f639010000000d61c783010000000d95c39e010000000ae5b028010000000d79f574010000000b4da85e010000000b4da85e0100000008e4422b0100000006a03e480100000004f82eb6010000000749de1c0100000005cc367f010000000585893c01000000042426ed0100000001a80f9201000000077446110100000005cc367f01000000065579a80100000004c01b3e01000000027c175b0100000001a80f9201000000027c175b0100000001a80f9201000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,21,15],⟨[0,1],[]⟩⟩,[(5551,.height 5),(5551,.height 6),(5551,.height 7),(50541,.vote 1 2),(11199,.vote 2 3),(6393,.vote 5 6),(15214,.vote 6 7)],0x10000000fa54790010000000dc8d559010000000c684ec4010000000a8bdc8d010000000e27e7ba010000000a6f034c010000000a8bdc8d0100000008929115010000000b1178a701000000094978d001000000094978d001000000074682fa8100000004f685e80100000003b8e46e01000000059556a5010000000457b52b010000000457b52b01000000031a13b101000000013da17a010000000457b52b0100000003b8e46e0100000001dc723701000000013da17a01000000013da17a01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,21,21],⟨[0,1],[]⟩⟩,[(8286,.height 5),(14915,.height 7),(48929,.vote 1 2),(4376,.vote 5 6),(9103,.vote 6 7),(7763,.both 1 2),(6629,.nested 6 7)],0x10000001100ff3dc10000000f57a3023100000013bcea65510000000ebf6613410000001236822ba10000000cc5a38be100000010adeab6a10000000bc9680e0100000011d3637a110000000cb53bc2410000000ee18f58f100000009fe7583e10000000709b52ec1000000058e6685810000000a331c7791000000062c6dd8010000000858c16eb100000004a152620100000001da20f4010000000b6af9e0810000000726d8e641000000094566e6a1000000055d2321e100000001da249d81000000060852529100000002c7316e0100000004a40b5ce100000001da20f401000000000000000,0x40004006,6⟩,
  ⟨⟨[0,0,1,1,5,15,21,23],⟨[0,1],[]⟩⟩,[(6719,.height 5),(6719,.height 6),(6719,.height 7),(63290,.vote 1 2),(5789,.vote 5 6),(10763,.vote 6 7)],0x10000001121dcc3010000000ee12a7c010000000f04a484010000000cbc12db8100000010eaa776010000000c6942e8010000000cbc12db810000000a2890a1010000000ce83206010000000ace3088010000000ace308801000000087ac21c810000000601db68010000000481648e01000000069ba48c0100000005018c2c0100000005419ffb0100000003c1292101000000018076da010000000601db68010000000481648e01000000018076da010000000240b24701000000018076da01000000000000000,0x800001006,6⟩,
  ⟨⟨[0,0,1,1,5,15,21,29],⟨[0,1],[]⟩⟩,[(7486,.height 5),(7486,.height 6),(7486,.height 7),(65678,.vote 1 2),(5257,.vote 5 6),(6608,.vote 6 7)],0x100000012e905c20100000010667e74010000001088fc88010000000dfd08628100000012b6e349010000000db1d4ad010000000dfd0862810000000b2f4d5f010000000de9c9c6010000000bc34418210000000bc3b8fa01000000093f5e248100000006b168d00100000005050e9c01000000075cc0180100000005db3bb6010000000593d75801000000042ee1820100000001ac5a340100000006b168d00100000005050e9c0100000001ac5a34010000000282874e0100000001ac5a3401000000000000000,0x41400406,6⟩,
  ⟨⟨[0,0,1,1,5,15,21,31],⟨[0,1],[]⟩⟩,[(5813,.height 5),(5813,.height 6),(5813,.height 7),(54611,.vote 1 2),(9895,.vote 2 3),(7490,.vote 5 6),(10564,.vote 6 7)],0x1000000104c3ad2010000000e594bc5010000000cfe39ac010000000b0b4a9f010000000ee9b38b010000000b03d571010000000b0b4a9f010000000910e664010000000bb19a4e0100000009beab410100000009beab410100000007c08c6f0100000005327d780100000003e5de1a0100000005d8cd2701000000048c2dc901000000048c2dc901000000033f8e6b01000000014c9f5e0100000003e5de1a01000000014c9f5e01000000014c9f5e01000000000000000,0x800004006,6⟩,
  ⟨⟨[0,0,1,1,5,15,21,47],⟨[0,1],[]⟩⟩,[(2451,.height 6),(4956,.height 7),(31010,.vote 1 2),(43095,.vote 2 3),(11000,.vote 5 6),(7488,.vote 6 7)],0x1000000088ed40d0100000007bae9900100000006e6ff1301000000061314960100000007bae9900100000006131496010000000613149601000000053f2a19010000000613149601000000053f2a1901000000053f2a1901000000046b3f9c010000000397551f0100000002c36aa20100000002c4f6240100000002372b500100000002372b500100000001a9607c01000000011b95a80100000000d25efb01000000008c3f5201000000000000000,0x1000400000a020000006,7⟩,
  ⟨⟨[0,0,1,1,5,15,21,63],⟨[0,1],[]⟩⟩,[(2,.height 6),(5971,.height 7),(18540,.vote 0 1),(42796,.vote 1 2),(28589,.vote 2 3),(4102,.vote 6 7)],0x10000000601c56f010000000556e1e00100000004dfecd1d1000000043daf6251000000059f9052010000000449c93401000000043daf6251000000039ee5a501000000042577d7010000000383ab8d410000000383ab8d4100000002e7e9e5010000000306265f81000000025b42d0810000000356288d0100000002ab53a40100000002ab53a40100000002007ebb010000000155a9d20100000000001d4c01000000000000000,0xc000040000200020006,7⟩,
  ⟨⟨[0,0,1,1,5,15,21,85],⟨[0,1],[]⟩⟩,[(13765,.height 5),(24714,.height 7),(36607,.vote 1 2),(2737,.both 1 2),(16301,.wait 1 2 1),(201,.successor 3),(201,.successor 4),(5475,.both 5 6)],0x100000017727c52910000001551c7c3610000002070ee02d10000001650d411e10000001af545698100000011f878ed810000001ade31204100000011f87224510000001e44ce4e0100000013cfe9169100000018b20e66010000000f4538be010000000947a23371000000071b7668e100000019be6bdb610000001040ad6c41000000159044a7b10000000c563dc0110000000586257c010000000e78908f610000000684a56e710000000b12027cd100000004587250e1000000000000000,0x20000200,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,5,15,21,87],⟨[0,1],[]⟩⟩,[(12827,.height 5),(23242,.height 7),(40498,.vote 1 2),(2604,.both 1 2),(15239,.wait 1 2 1),(191,.successor 3),(191,.successor 4),(5208,.both 5 6)],0x100000015fd98c2a100000013ff1649610000001e6b7334b100000014ede1fd010000001947b69dc100000010db0ffc810000001931c0b8c100000010db08a9810000001c62242d3100000012966fc68100000017286bebc10000000e53bb790100000008b53eec8100000006abd8cf01000000185d53f3410000000f42e3f201000000147c55da010000000b96142fc10000000531eafc01000000061c5f67810000000412f1f701000000000000000,0x40000000,5⟩,
  ⟨⟨[0,0,1,1,5,15,21,93],⟨[0,1],[]⟩⟩,[(13497,.height 5),(24591,.height 7),(37522,.vote 1 2),(18744,.wait 1 2 1),(200,.successor 4),(5446,.both 5 6)],0x100000017439423c1000000151a2473c1000000201f8db641000000161db1c3c10000001ac9ba25c100000011e1b5c3c10000001ab2d6c5c100000011e1b7d2a10000001df620fda100000013f442fc41000000188967fe410000000f31c19401000000093bf4f4e100000007128000c10000001bc265306100000011187d81510000001569cce7810000000c466cb631000000057f1bba010000000afa7cc7e10000000452d4d7c1000000000000000,0x8000000,5⟩,
  ⟨⟨[0,0,1,1,5,15,21,95],⟨[0,1],[]⟩⟩,[(3332,.height 5),(32050,.height 7),(33085,.vote 1 2),(16914,.wait 1 2 1),(518,.successor 4),(14100,.both 5 6)],0x10000001721b546810000001511559a810000001f1b6defe100000015ed0f9a810000001a4af34a010000001207980a810000001a0fab820100000012079a9ac10000001d0b1b152100000013dcba2f8100000017ff5617010000000fc8a8340100000009c616ca4100000007b5b9ae810000001e3a5906c1000000138765276100000017aa010ee10000000e1d5a9da10000000729ea6c010000000420c47881000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,21,127],⟨[0,1],[]⟩⟩,[(27088,.height 7),(64987,.vote 1 2),(7925,.vote 5 6)],0x10000001966441401000000165f45a40100000016c9150b01000000137e114681000000191aafef01000000130cb30f01000000137e1146810000001005b49f0100000014281e99c100000010e8710e0100000010e8710e010000000d701466810000000c1bf9c0010000000914fb50010000000f22f830010000000c1bf9c0010000000c1bf9c0010000000914fb5001000000060dfce001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,15,23,2],⟨[0,1],[]⟩⟩,[(13674,.height 7),(39359,.vote 1 2),(7740,.vote 5 6),(22426,.vote 6 7),(2936,.both 1 2),(191,.successor 3),(191,.successor 4),(5186,.both 5 6),(8297,.nested 6 7)],0x10000000c91c77c010000000b2edb39c10000000c4c276b610000000a370e68c10000000c96d125c1000000097a9e1dc10000000a5edb124100000008698adba10000000afd1e74b100000009034ef78100000009154c11c10000000735d17cc100000004ce9c0ae1000000039aeed0c100000004018cbb8100000003012071110000000133aca601000000068f683e0100000005c6524ec100000005685bd0c100000004abeb85c10000000434ae96a100000004ce72b281000000039acb8ac100000001cd6c6be100000001339584c100000001cd7ce6a10000000133a08141000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,23,3],⟨[0,1],[]⟩⟩,[(2438,.height 5),(12183,.height 7),(45680,.vote 1 2),(7723,.vote 5 6),(22122,.vote 6 7),(109,.successor 3),(109,.successor 4),(2956,.both 5 6),(6680,.nested 6 7)],0x10000000db14c31010000000c41e293010000000bd23bcf810000000a74793c810000000da02552810000000a61c332810000000a0870fc81000000089c2055410000000a87b451e1000000093981618100000008c10a860100000007612dda8100000004eb8407c100000003b09c4d8100000004199601010000000313287061000000013ae25a0100000006b8e7fe010000000588efd481000000057639ca81000000044e081a4100000004eb69268100000003b086cc8100000001d84e26c1000000013ad7998100000001d84e26c1000000013ad79981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,23,5],⟨[0,1],[]⟩⟩,[(9258,.height 5),(16665,.height 7),(22879,.vote 1 2),(7712,.vote 5 6),(19414,.vote 6 7),(16665,.both 1 2),(7407,.nested 6 7)],0x10000001072a48df10000000f8cd0354100000019b1343c810000001180bdb3c1000000138c7af5e10000000d34fa6ea10000001596a534210000000df7c9004100000016b2a5cd010000000ed469b6c100000012be0f90810000000ba3c077a100000008470d6ac1000000063548b08100000006e5d2c801000000052c5e16010000000211bf3c01000000106157ae81000000094ffd83810000000d4fa84421000000073e38c9410000000f5872924100000008471867410000000c46c327e1000000063553ad01000000031aaf54c10000000211ca3881000000031a9eda010000000211bf3c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,23,7],⟨[0,1],[]⟩⟩,[(6136,.height 5),(11044,.height 7),(47722,.vote 1 2),(8494,.vote 5 6),(21695,.vote 6 7),(4909,.nested 6 7)],0x10000000f4a957be10000000d5f0f67e10000000d5f0f67e10000000ba8344c810000000f390729010000000b61fb01010000000b61fb010100000009999192c10000000bfffa16210000000a491efac10000000a02e5af41000000083a7c4101000000057c4c1f41000000041d36cd810000000492436701000000036db0b881000000015f0c2a01000000062c03a48100000004cce6ffc1000000057c7467c1000000041d57c301000000020eadb641000000015f1e7981000000020ea83801000000015f1ad001000000000000000,0x8000000000000,5⟩,
  ⟨⟨[0,0,1,1,5,15,23,9],⟨[0,1],[]⟩⟩,[(5747,.height 5),(5747,.height 6),(5747,.height 7),(38839,.vote 1 2),(18627,.vote 2 3),(9952,.vote 5 6),(15340,.vote 6 7)],0x100000010b2ff6a010000000ec5ba8f010000000cd875b4010000000aeb30d9010000000ec5ba8f010000000aeb30d9010000000aeb30d90100000008fdebfe010000000b8f9d220100000009a258470100000009a258470100000007b5136c01000000052362480100000003da89b601000000047ef5ff0100000003361d6d010000000148d8920100000008597fb50100000005c7ce910100000005c7ce9101000000047ef5ff01000000052362480100000003da89b60100000001ed44db010000000148d892010000000148d89201000000000000000,0x20000000000,5⟩,
  ⟨⟨[0,0,1,1,5,15,23,11],⟨[0,1],[]⟩⟩,[(4607,.height 5),(4607,.height 6),(4607,.height 7),(35869,.vote 1 2),(31393,.vote 2 3),(9803,.vote 5 6),(9113,.vote 6 7)],0x10000000d62fd92010000000bd7918b010000000a4c25840100000008c0b97d010000000bd7918b0100000008c0b97d0100000008c0b97d0100000007354d76010000000944882a0100000007b91c230100000007b91c2301000000062db01c01000000041e7568010000000316d80e01000000039aa6bb01000000029309610100000001079d5a0100000004a2441501000000039aa6bb010000000316d80e01000000018b6c070100000001079d5a0100000001079d5a01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,5,15,23,13],⟨[0,1],[]⟩⟩,[(6052,.height 5),(6052,.height 6),(6052,.height 7),(55428,.vote 1 2),(1816,.vote 2 3),(6374,.vote 5 6),(18226,.vote 6 7)],0x10000000fceab44010000000dc738c0010000000d86fb70010000000b7f88ec010000000f5decf6010000000b4f07ee010000000b7f88ec010000000947956a010000000bf801be0100000009fdf1fc0100000009dc7b170100000007d50893010000000569316001000000040ee5080100000004bc0b34010000000361bedc01000000015a4c58010000000616578c0100000004bc0b34010000000569316001000000040ee508010000000207728401000000015a4c5801000000015a4c5801000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,23,15],⟨[0,1],[]⟩⟩,[(4493,.height 5),(4493,.height 6),(4493,.height 7),(45371,.vote 1 2),(21949,.vote 2 3),(7955,.vote 5 6),(11245,.vote 6 7)],0x10000000d0e3096010000000b8c8d71010000000a0aea4c0100000008894727010000000b8c8d7101000000088947270100000008894727010000000707a402010000000909d2de0100000007882fb90100000007882fb90100000006068c940100000004045db8010000000303464a010000000383d201010000000282ba93010000000101176e010000000383d201010000000303464a010000000181a325010000000101176e010000000101176e01000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,15,23,21],⟨[0,1],[]⟩⟩,[(6760,.height 5),(12168,.height 7),(61699,.vote 1 2),(5278,.vote 5 6),(8688,.vote 6 7),(5408,.nested 6 7)],0x100000010518d20010000000e340450010000000e340450010000000c167b8001000000102726a2010000000bec1502010000000c167b800100000009ce8c32010000000cff9c2a010000000abfcee4010000000ab4c62f0100000008708f070100000005bde1100100000004886e500100000005095e200100000003c70698010000000182cf7001000000078e0d3001000000060b3dc001000000060b3dc00100000004886e50010000000182cf700100000002443728010000000182cf7001000000000000000,0x100002006,6⟩,
  ⟨⟨[0,0,1,1,5,15,23,23],⟨[0,1],[]⟩⟩,[(3383,.height 5),(10416,.height 7),(51651,.vote 1 2),(9160,.vote 5 6),(22683,.vote 6 7),(2707,.nested 6 7)],0x10000000d007321410000000b75a83c410000000b75a83c4100000009eadd57410000000d0073214100000009eadd574100000009eadd574100000008601272410000000a7c0ed5e1000000090e4ef04100000008e7959bc10000000770276101000000054a7ca8410000000433d84281000000039d0df70100000003195c960100000001b91cce0100000003066a1f410000000244d0f70100000000c19ea68100000001225d7f0100000000c193aa01000000000000000,0x2000000000400000006,6⟩,
  ⟨⟨[0,0,1,1,5,15,23,29],⟨[0,1],[]⟩⟩,[(4714,.height 5),(4714,.height 6),(4714,.height 7),(45452,.vote 1 2),(24847,.vote 2 3),(8535,.vote 5 6),(7026,.vote 6 7)],0x10000000db2958c010000000c1dfa72010000000a895f580100000008f4c43e010000000c1dfa720100000008f4c43e0100000008f4c43e010000000760292401000000097ba29c0100000007e707820100000007e707820100000006526c68010000000436f2f001000000032936340100000003b014920100000002a257d601000000010dbcbc010000000436f2f0010000000329363401000000010dbcbc01000000010dbcbc01000000000000000,0x1200008006,6⟩,
  ⟨⟨[0,0,1,1,5,15,23,31],⟨[0,1],[]⟩⟩,[(3955,.height 5),(3955,.height 6),(3955,.height 7),(39990,.vote 1 2),(32003,.vote 2 3),(9339,.vote 5 6),(6805,.vote 6 7)],0x10000000b7dfd6a010000000a2a878f0100000008d711b40100000007839bd9010000000a2a878f0100000007839bd90100000007839bd901000000063025fe0100000007f4c3220100000006a14d470100000006a14d4701000000054dd76c0100000003893a480100000002a6ebb601000000031812ff010000000235c46d0100000000e24e920100000002a6ebb60100000000e24e920100000000e24e9201000000000000000,0x1200000a002,6⟩,
  ⟨⟨[0,0,1,1,5,15,23,47],⟨[0,1],[2]⟩⟩,[(904,.height 6),(60166,.vote 1 2),(13278,.both 1 2),(12374,.late 2 7),(13278,.late 2 8)],0x1000000106eacb0610000000f0eb5a8c100000013dd475f910000000ed6ddc40100000011e91f42c10000000d1431b0c100000011bfa76d710000000cdc59cc01000000107c2d7d410000000bdf17d0010000000e81a9854100000009e493d80100000009e493d801000000076b6ee20100000005ef8be8010000000473a8ee0100000002f7c5f4010000000473a8ee0100000002f7c5f401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,23,47],⟨[0,1,2],[]⟩⟩,[(5788,.height 6),(5788,.height 7),(48969,.vote 1 2),(37121,.vote 2 3),(2335,.vote 5 6)],0x1000000088b9117010000000859fc38010000000706e1ea81000000099e24d6810000000707c286810000000712e4de0100000005bc915e810000000714d2614100000005ba5fd88100000005ddf865010000000492c73d01000000044ff93001000000033bfae401000000029662500100000001f0c9bc01000000014b31280100000001f0c9bc01000000014b312801000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,15,23,63],⟨[0,1],[2]⟩⟩,[(81380,.vote 1 2),(3971,.late 2 7),(14649,.late 2 8)],0x10000000f74479e010000000d5f8eaa010000000bc41fe6e10000000b4ad5b6010000000e5610d3810000000b4ad5b60100000009fceb1f1100000009361cc20100000009e51138e100000009361cc2010000000817e5f781000000072163ce01000000072163ce01000000050caada01000000068c71ec0100000004e9557101000000034638f60100000000e338f201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,23,63],⟨[0,1,2],[]⟩⟩,[(6444,.height 6),(6444,.height 7),(68214,.vote 1 2),(18899,.vote 2 3)],0x100000008a45f300100000008a45f30010000000733a4a8010000000aa897880100000007c722780100000007bdea9b01000000065667f0010000000733a4a80100000005c2ea2001000000063dd2f80100000004cd187001000000050a8cdc010000000399d2540100000002e1751001000000022917cc010000000170ba88010000000170ba8801000000000000000,0x6,7⟩,
  ⟨⟨[0,0,1,1,5,15,23,87],⟨[0,1],[]⟩⟩,[(5799,.height 5),(18705,.height 7),(48430,.vote 1 2),(673,.vote 5 6),(3844,.both 1 2),(6892,.wait 1 2 1),(283,.successor 3),(2751,.successor 4),(7687,.both 5 6),(4936,.successor 6)],0x100000010385349c10000000ebe998a0100000015b16720c10000000f6348f36100000011fe9813e10000000c4f5523e100000011de6002e10000000c4f634011000000122cd2f9610000000d861bdfd10000000ebcc5ff210000000a689593010000000627b54eb1000000049dbec6610000000a4230a24100000007b1996db10000000313de5601000000049dc623b10000000313cf9b61000000000000000,0x1000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,5,15,23,95],⟨[0,1],[]⟩⟩,[(22431,.height 7),(41506,.vote 1 2),(1520,.vote 5 6),(8396,.wait 1 2 1),(4678,.successor 4),(13074,.both 5 6),(8396,.successor 6)],0x1000000106a7ef3410000000ed8f38a410000001510ef5b810000000f787b624100000011bcf51d410000000c8c61b6410000001185f7f7410000000c8c6143e100000010d96a99010000000de70b7bc10000000dae341bc10000000acbff110100000006463484a100000004b4affc410000000ac3d20d7100000007d7b7ef11000000032316d201000000032315ed41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,23,127],⟨[0,1],[]⟩⟩,[(21392,.height 7),(63733,.vote 1 2),(14875,.vote 5 6)],0x10000001557ad2c0100000012f3a57c0100000013203d800100000010bc35d00100000014c9d141010000001001c1e1010000001056df6e010000000d9dba310100000010bc35d0010000000e582e20010000000e582e20010000000bf426700100000009901ec001000000072c17100100000009901ec001000000072c17100100000004c80f6001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,29],⟨[0,1],[]⟩⟩,[(3271,.height 5),(5836,.height 6),(25344,.vote 1 2),(56858,.vote 2 3),(8691,.vote 5 6)],0x100000008103a6201000000070bacb90100000006071f10010000000502916701000000070bacb9010000000502916701000000050291670100000003fe03be01000000056026ec01000000045b994301000000045b99430100000003570b9a0100000001f4e86c01000000014df048010000000118c08f0100000000bb2b0a01000000000000000,0x3000018002,7⟩,
  ⟨⟨[0,0,1,1,5,15,31,2],⟨[0,1],[]⟩⟩,[(13962,.height 7),(47709,.vote 1 2),(24557,.vote 6 7),(190,.successor 4),(5166,.both 5 6),(8417,.nested 6 7)],0x10000000d376d0d510000000b6bc452910000000acf468d4100000009ac4156410000000cb3d581c10000000994ec05c1000000091bc4914100000007d98fe8610000000912b2212100000007e2faf841000000076a92fec100000006327bde4100000004f529a5a100000003b7dc0a41000000031944ccf1000000013d49960100000007a3a1ea5100000006769dfa910000000555bfc941000000053e6a78c10000000421b32661000000042b1e3641000000031943e74100000001dbf1aea1000000013d48de41000000013d53dac1000000000000000,0x1000000000,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,3],⟨[0,1],[]⟩⟩,[(14220,.height 7),(47597,.vote 1 2),(24155,.vote 6 7),(193,.successor 4),(5261,.both 5 6),(8573,.nested 6 7)],0x10000000cfb4db4810000000ba1c8f2410000000b025fba1100000009d9fbf5410000000cefe9f06100000009c23d28610000000946d1a44100000007feaadd31000000093da70f31000000080850b0d1000000078dad6d51000000064fce8d31000000050c9f60d100000003c97b80a10000000327dbd4e100000001431fba0100000006954a0a41000000056f0cea4100000005574e1d6100000004354baf31000000043ef182d10000000327ff3c3100000001e4d00fd100000001433c0ca1000000014329bd21000000000000000,0x40000000,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,5],⟨[0,1],[]⟩⟩,[(9815,.height 5),(17667,.height 7),(24105,.vote 1 2),(22894,.vote 6 7),(17667,.both 1 2),(7852,.nested 6 7)],0x10000001085fdbc510000000f925534c10000001ae4544ed10000001154c9df0100000013cf8c81a10000000d16696fe1000000166b0c3b410000000de4eb4a0100000016d97870110000000e4285b101000000127fbcfde10000000af818120100000008c679a8010000000694db3e01000000057c0c090100000002319e6a01000000115d6c671100000009a71f6c010000000e1c8029e10000000750100c010000000f2bcdfd1100000007adaa73010000000beae1bfe1000000057c0c0901000000034a6d9f0100000002319e6a0100000002319e6a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,7],⟨[0,1],[]⟩⟩,[(6063,.height 5),(10913,.height 7),(47454,.vote 1 2),(8223,.vote 5 6),(22496,.vote 6 7),(4850,.nested 6 7)],0x10000000f1c2387c10000000d367397c10000000d367397c10000000b84cc94010000000f0acb39010000000b3f6b59010000000b3f6b5901000000097c6c06810000000bdb89c7410000000a29e2c38100000009e48188810000000821823601000000056baaeb810000000410c11b01000000036351b101000000015aed7a01000000061916ac0100000004be2cdb81000000056ba398810000000410b9c8010000000208593a81000000015ae62701000000015aed7a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,9],⟨[0,1],[]⟩⟩,[(7879,.height 5),(14183,.height 7),(19922,.vote 1 2),(21448,.vote 2 3),(16082,.vote 6 7),(14183,.gap 1 3),(6303,.nested 6 7)],0x10000000b72904de10000000a9124c8e10000000e8797456100000009afb943e1000000163fde17010000000dcbbf328100000011b7ac33c10000000b277725410000000cdb480de100000007ece239e10000000e9e2a146100000008ce533d21000000070b7b48c100000005489ec08100000004672be88100000001c2e5b0010000000e52d47f0100000007a19b4a810000000b184b7a8100000005dec615410000000955790461000000046715052100000002a43d10c100000001c2d3608100000001c2d70a01000000000000000,0x8000,6⟩,
  ⟨⟨[0,0,1,1,5,15,31,11],⟨[0,1],[]⟩⟩,[(5946,.height 5),(10703,.height 7),(23355,.vote 1 2),(34400,.vote 2 3),(10137,.vote 6 7),(10703,.gap 1 3),(4757,.nested 6 7)],0x100000008a386352100000007f96867210000000af6f22fa1000000074f4a9921000000108648e1810000000a6930d1810000000d0d213941000000086ad592c100000009b3b8d32100000005fb0efd210000000ac3eb712100000006a52e9fe10000000550f3ee4100000003fcb67d81000000035295060100000001543b9c0100000005c2602f81000000046e22bec100000003529999e100000001fe5ee84100000001543f458100000001543b9c01000000000000000,0x8004000,6⟩,
  ⟨⟨[0,0,1,1,5,15,31,13],⟨[0,1],[]⟩⟩,[(7029,.height 5),(12652,.height 7),(60852,.vote 1 2),(13758,.vote 6 7),(86,.nested 2 3),(5623,.nested 6 7)],0x1000000106a976b210000000e3820f0a10000000e532aafb10000000c02eff5c100000010709305010000000c04446a010000000c695e20c100000009f341c7410000000c26e3f08100000009e0eeebe10000000a364aba6100000007dafec2210000000648c9f9c100000004b697f08100000003ed81ab01000000019233de0100000006e9a897c1000000053ca62d41000000057faf206100000003ed7d1721000000025b484ec10000000192303481000000019233de01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,15],⟨[0,1],[]⟩⟩,[(5527,.height 5),(9948,.height 7),(53653,.vote 1 2),(4594,.vote 2 3),(11909,.vote 6 7),(9948,.nested 2 3),(4421,.nested 6 7)],0x10000000ba4a384a10000000a310c90a10000000769833ea100000006cb5e71410000001272910d010000000c358b2901000000097671a14100000007d2e2a5c100000006bb8ffea1000000058f205fa100000007c85b07a1000000062d3bd66100000004f0f72d4100000003b4bac1810000000316a4c901000000013c41ea01000000041e1ce7c10000000316970d6100000001da526441000000013c36ed81000000013c41ea01000000000000000,0x100080402,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,5,15,31,21],⟨[0,1],[]⟩⟩,[(6798,.height 5),(12237,.height 7),(59093,.vote 1 2),(3983,.vote 5 6),(12450,.vote 6 7),(5439,.nested 6 7)],0x10000001044091e410000000e23709d410000000e489498410000000c1ce5394100000010189dee010000000bd76cec010000000c1ce5394100000009b6d46b010000000cd2e7e3a10000000a8b6847610000000a8b6847610000000843e8ab2100000005c6329441000000048eff388100000003cc7632010000000184fc14010000000781759da100000005fc740b6100000005fc740b61000000047772792100000001850710810000000184fc1401000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,23],⟨[0,1],[]⟩⟩,[(4860,.height 5),(8748,.height 7),(45683,.vote 1 2),(19534,.vote 2 3),(6026,.vote 5 6),(11261,.vote 6 7),(3888,.nested 6 7)],0x10000000d40b728010000000bbb6330010000000a360f380100000008b0bb40010000000bbb63300100000008b0bb400100000008b0bb4001000000072b674801000000096dd10301000000081233c10100000007da957901000000067110a5010000000420bf5801000000034246380100000002b73a8401000000011617680100000004585da001000000034246380100000001161768010000000116176801000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,29],⟨[0,1],[]⟩⟩,[(5709,.height 5),(5709,.height 6),(5709,.height 7),(51523,.vote 1 2),(19238,.vote 2 3),(5255,.vote 5 6),(6856,.vote 6 7)],0x1000000108724da010000000e9d22f5010000000cc2b74c010000000ac91f2b010000000e694a02010000000a954638010000000ac91f2b0100000008ab4453010000000b16e49781000000092ce2b281000000092ce2b2810000000742e0cd81000000051aafb80100000003d403ca010000000330add3010000000146abee01000000051aafb80100000003d403ca010000000146abee010000000146abee01000000000000000,0x20002,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,31],⟨[0,1],[]⟩⟩,[(5058,.height 5),(5058,.height 6),(5058,.height 7),(48232,.vote 1 2),(23919,.vote 2 3),(5842,.vote 5 6),(6832,.vote 6 7)],0x10000000eb2795c010000000d0057aa010000000b4e35f801000000099c1446010000000ce6893801000000098245d401000000099c14460100000007d02422010000000a061481010000000853f2cf010000000853f2cf0100000006a1d11d010000000485af3001000000036443640100000002d38d7e0100000001216bcc01000000036443640100000001216bcc0100000001216bcc01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,47],⟨[0,1],[]⟩⟩,[(6824,.height 6),(6824,.height 7),(38164,.vote 1 2),(39881,.vote 2 3),(1485,.vote 6 7),(6824,.nested 2 3)],0x10000000ac785fd010000000971dc2b010000000789c4ff01000000067b81fc010000000f3f5fea810000000a4a56de81000000085b2af40100000006dbc6c2810000000664ea4b0100000005400f970100000006c688870100000005400f9701000000056a8c0e01000000040fe90a810000000249b56801000000018678f0010000000249b56801000000018678f001000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,63],⟨[0,1],[]⟩⟩,[(6763,.height 6),(6763,.height 7),(47750,.vote 1 2),(31961,.vote 2 3),(6763,.nested 2 3)],0x10000000a84bfdf41000000093223e981000000074e69af0100000006547caa610000000ef71f17010000000a0d6e18810000000820072ec100000006a6b87c01000000062c2d25810000000509f09c01000000068cebfe010000000509f09c01000000054a6fd70100000003c774750100000002447913010000000182fb62010000000182fb6201000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,15,31,95],⟨[0,1],[]⟩⟩,[(21091,.height 7),(45036,.vote 1 2),(1393,.vote 5 6),(7894,.both 1 2),(4399,.successor 4),(12293,.both 5 6),(7894,.successor 6)],0x10000000f886b05710000000e1f72e25100000013c355e4d10000000e8bf0282100000010e6f693610000000bedba11e10000001070d613e10000000bcc8383310000000f28763f910000000aecc6fce10000000cd1ace8a10000000a24c3e50100000005e6437511000000046cae5721000000075fd011a100000002f3236e0100000002f31ca021000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,31,127],⟨[0,1],[]⟩⟩,[(18861,.height 7),(71892,.vote 1 2),(9247,.vote 5 6)],0x1000000120691a6a10000000feaf38fa100000010157844010000000de32d000100000011e57fc5010000000dae4397010000000de32d00010000000b92a580010000000e328b1d810000000c16ed06810000000c16ed068100000009fb4eef81000000086e785c010000000652da45010000000652da450100000004373c2e01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,15,47],⟨[0,1],[]⟩⟩,[(14121,.height 6),(30260,.vote 1 2),(37483,.vote 2 3),(679,.vote 4 5),(3911,.both 1 2),(2099,.successor 3),(7823,.both 4 5),(3624,.successor 5)],0x1000000098e2fec1100000008ae5a97c10000000a52c23ce100000007be16579100000009898a90c100000006b8bd6a0100000007be23c65100000006b8b68f0100000005dd8df96100000003fd11f93100000003fd18b091000000030cdbc3610000000547799bf10000000258a4a60100000001e0897061000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,1,5,15,63],⟨[0,1],[]⟩⟩,[(14086,.height 6),(36568,.vote 1 2),(49347,.vote 2 3)],0x10000000c980790010000000b05069e01000000097205ac0100000007df04ba010000000b05069e0100000007df04ba0100000007df04ba01000000064c03c80100000007df04ba01000000064c03c801000000064c03c80100000004b902d60100000004b902d601000000032601e401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,21,2],⟨[0,1],[]⟩⟩,[(10200,.height 5),(6382,.height 6),(39845,.vote 1 2),(3846,.vote 3 4),(27837,.vote 5 6),(2127,.successor 2),(5945,.both 3 4),(3818,.successor 4)],0x10000000cfa8839a10000000b697903f10000000a9b88900100000009e4f1660100000009fc4b4f510000000721eea751000000066b5e80a100000005b4c756a100000007d87e06c10000000721e6dcc100000004fe22260100000004478afc0100000004c14428f10000000390f30ac10000000223c57e01000000016d2e5401000000068f37bfa100000005b4bfb3f100000004fe3d93e100000002da63ab510000000223d384a10000000390f30ac1000000016d2e5401000000016d2db4a1000000000000000,0x8000000002,5⟩,
  ⟨⟨[0,0,1,1,5,21,3],⟨[0,1],[]⟩⟩,[(10652,.height 5),(6665,.height 6),(41330,.vote 1 2),(3422,.vote 3 4),(25515,.vote 5 6),(2222,.successor 2),(6208,.both 3 4),(3987,.successor 4)],0x10000000d8de4cb010000000beb13aa010000000af1d31c010000000a332331010000000a6dbe42010000000772eff00100000006b4337b0100000005f58390010000000831820f810000000772d224810000000536cf6d0100000004781f820100000004f72fcf0100000003b9628d81000000023c0fc101000000017d5fd60100000005f59452010000000536cd6f0100000002fad06e01000000023c13f90100000003b9628d81000000017d5fd601000000017d556801000000000000000,0x100000002,5⟩,
  ⟨⟨[0,0,1,1,5,21,5],⟨[0,1],[]⟩⟩,[(26086,.height 6),(16646,.vote 1 2),(7544,.vote 5 6),(11327,.both 1 2),(7896,.successor 2),(11327,.both 3 4),(5247,.successor 4),(13926,.nested 5 6)],0x10000000fe178a0010000000f4cc1d76100000015485656f10000000f1a3b96210000000f4cc1d76100000009dd26d4a10000000f1a3b962100000008fb3738f1000000144a50cf910000000d7edc1e110000000d7edc1e11000000080f4a83c10000000c3b060b2100000006cb77f9f100000006cb77f9f100000002b7cd00010000000ef2db60e1000000090f513e81000000090f513e810000000413b7aae10000000c3b1107a100000006cb8121b100000006cb8121b100000002b7d4530100000006cb6f73f100000002b7c62e6100000002b7c62e61000000000000000,0x400,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,5,21,7],⟨[0,1],[]⟩⟩,[(12994,.height 5),(9077,.height 6),(38045,.vote 1 2),(2718,.vote 3 4),(19896,.vote 5 6),(4898,.both 1 2),(8455,.both 3 4),(3917,.successor 4)],0x10000000dfbae26410000000c2c6fa99100000011b62929110000000d74fa42010000000b51f17d71000000081da166f10000000b91b68bd1000000081d95f3610000000def973ef10000000a24e920b10000000913cb699100000006162b9a01000000082243173100000005126f75b10000000437f35441000000020763de010000000719e25521000000030b1c486100000005126f75b1000000020763de0100000002075bb361000000000000000,0x400002,5⟩,
  ⟨⟨[0,0,1,1,5,21,9],⟨[0,1],[]⟩⟩,[(8790,.height 5),(6826,.height 6),(22112,.vote 1 2),(5750,.vote 2 3),(21693,.vote 3 4),(22580,.vote 5 6),(6359,.both 1 2),(3928,.successor 2),(1964,.successor 4)],0x10000000c2ffda0010000000ba4e61ab10000000c965e82b100000009278568010000000c34c2dc2100000007a0f4d56100000009a9bffa11000000061a58f0010000000864415db100000005570dd20100000007a0f63fb10000000493c2b4010000000515fd46110000000249e15a0100000003d07ea9b10000000186963c01000000061a69ec21000000030d3221610000000515fd46110000000249e15a0100000003d07ea9b10000000186963c0100000001869be561000000000000000,0x200002,5⟩,
  ⟨⟨[0,0,1,1,5,21,11],⟨[0,1],[]⟩⟩,[(6443,.height 5),(6443,.height 6),(36627,.vote 1 2),(7067,.vote 2 3),(21576,.vote 3 4),(21843,.vote 5 6)],0x10000000cb4a771810000000b43fb8f81000000095c5d3d0100000008a4074c010000000a14b32e0100000007335b6a01000000067b05790100000005c2af880100000005c2af8801000000050a599701000000050a599701000000045203a60100000002e157c401000000022901d301000000022901d3010000000170abe20100000002e157c401000000022901d3010000000170abe201000000000000000,0x10002,5⟩,
  ⟨⟨[0,0,1,1,5,21,13],⟨[0,1],[]⟩⟩,[(728,.height 5),(13086,.height 6),(30968,.vote 1 2),(19666,.vote 3 4),(35472,.vote 5 6),(79,.both 1 2)],0x10000000db08946910000000c27bda8c10000000ababb83b10000000aa4e53e010000000c2c97f12100000009157c5061000000079f6fb751000000078e73ba01000000078a9baf5100000007799fb2010000000611c9d12100000006033af801000000046f4fe2f100000004632e2e0100000002f67e04c100000002ecc97401000000004a9dccf1000000003e7c180100000000335ca0c10000000029a810010000000004da4861000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,21,15],⟨[0,1],[]⟩⟩,[(8577,.height 5),(8577,.height 6),(46631,.vote 1 2),(16371,.vote 3 4),(19844,.vote 5 6)],0x10000000f563d30010000000d6b758a010000000c7611b7010000000b80ade4010000000d6b758a010000000995e63e0100000008a0826b0100000007ab1e980100000007ab1e980100000006b5bac50100000006b5bac50100000005c056f20100000003d58f4c0100000002e02b790100000002e02b790100000001eac7a60100000002e02b790100000001eac7a601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,21,21],⟨[0,1],[]⟩⟩,[(19112,.height 5),(14201,.height 6),(27899,.vote 1 2),(1051,.vote 3 4),(5396,.vote 5 6),(13229,.both 1 2),(6128,.successor 2),(12983,.wait 3 4 3)],0x100000012e9f254510000001199529301000000165c4d35310000001003139ac100000011995a47e10000000b4023a5a100000010031b4fa100000009a9dae281000000190b774be100000010d5b6bd6100000010d5c24cb10000000a364d79810000000e48a8151100000007ef7496d100000007ef7e38e1000000032c9676010000000fee2bcc11000000094eb7af51000000094ec15161000000044598f00100000007ef7aa8b1000000032c939c41000000032c9b5121000000000000000,0x100202,5⟩,
  ⟨⟨[0,0,1,1,5,21,23],⟨[0,1],[]⟩⟩,[(13497,.height 5),(13497,.height 6),(53098,.vote 1 2),(6319,.vote 5 6),(1249,.both 1 2),(12340,.wait 3 4 3)],0x10000001302a3d6710000001045cfecc100000011d2bcc6810000000f26fd1f810000000d8e3367610000000a3d2fb4210000000b3b2cc1e100000008dc25c08100000011578369510000000ea2983e010000000b1ca507910000000899f182810000000a67e61a11000000078acbe94100000004d32d96a100000003044df601000000078acbe94100000003044df6010000000304552b01000000000000000,0x8010,5⟩,
  ⟨⟨[0,0,1,1,5,21,29],⟨[0,1],[]⟩⟩,[(12817,.height 5),(12817,.height 6),(28370,.vote 1 2),(22846,.vote 3 4),(11118,.vote 5 6),(12033,.both 1 2)],0x1000000107dbbbe710000000f11e8c54100000017a9b04a0100000011305e240100000011f50cdee10000000bd50beba1000000122d73c3710000000b759418010000000fc8da79810000000a06e195010000000e5a27f68100000008982f1201000000099544b171000000044c1789010000000730ab678100000002dd6506010000000730ab678100000002dd65060100000002e32419a1000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,21,31],⟨[0,1],[]⟩⟩,[(11120,.height 5),(11120,.height 6),(55511,.vote 1 2),(3437,.vote 3 4),(10691,.vote 5 6),(8120,.both 3 4)],0x1000000114b8983010000000ee05220810000000ebdb731010000000d7f91e1010000000ced8a558100000009c59665810000000980d4fb010000000842afab010000000cffb6e5c10000000bc0c1108100000008b30530010000000774dfe00100000007680efdc100000005ad37bb0100000003ba6ff001000000027c4aa001000000027c4aa001000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,21,53],⟨[0,1],[]⟩⟩,[(38137,.height 6),(24840,.vote 1 2),(15144,.both 1 2),(7016,.successor 2),(14863,.wait 3 4 3)],0x100000016bfae50a1000000153e4ecc410000001ab18a9911000000136d09e441000000153e4dd7010000000df9b6c901000000136d08ef010000000c2881c2010000001f2ff995b1000000151417c46100000015141654810000000cc953310100000017b00b43e10000000f32929f510000000f32916cc10000000886377601000000091599651100000003a23dd64100000003a23ce101000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,1,5,21,55],⟨[0,1],[]⟩⟩,[(34199,.height 6),(49467,.vote 1 2),(16334,.wait 3 4 3)],0x1000000194567f041000000159ecca181000000169e6059a1000000139fad768100000011a07dc1010000000da23f6b010000000ed9cb47010000000ba32040010000001924a294a10000001401147dc10000000f49c3d4010000000b7752df010000001401147dc10000000e8bfcfd210000000b7752df0100000007a4e1ea0100000003fe4ee081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,21,61],⟨[0,1],[]⟩⟩,[(18921,.height 6),(53841,.vote 1 2),(27084,.vote 3 4),(154,.both 1 2)],0x100000010d59d67610000000ebd02b1810000000cd5d7eb010000000cb00142010000000ec6785bc10000000a8a81a9410000000891b72ac10000000875562c010000000891b72ac10000000875562c01000000066fa6caa1000000065800a101000000066fa6caa1000000065800a101000000044d966a81000000043aab1601000000000975aa41000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,5,21,63],⟨[0,1],[]⟩⟩,[(31218,.height 6),(52976,.vote 1 2),(15806,.vote 3 4)],0x10000001b1266210100000017953eab01000000186c143a0100000014eeecc401000000186c143a010000001171c54e010000001171c54e010000000df49dd8010000001171c54e010000000df49dd8010000000df49dd8010000000a777662010000000df49dd8010000000a777662010000000a7776620100000006fa4eec01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,23,2],⟨[0,1],[]⟩⟩,[(14922,.height 6),(40286,.vote 1 2),(3286,.vote 3 4),(20932,.vote 5 6),(2183,.successor 2),(6101,.both 3 4),(3918,.successor 4),(8373,.nested 5 6)],0x10000000d515393610000000bb5cd48b10000000aa858bf010000000a015868c100000009c7439f1100000007519c371100000006bbe850c100000005dae8316100000008b98d17310000000751a91b8100000005631b25c100000004642add8100000003a8df4c210000000176bc9e0100000006bb02cc6100000005dadad0b1000000051f8b4e2100000002ed665d11000000023210a66100000003a8d190810000000176b1a1810000000176c2d221000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,23,3],⟨[0,1],[]⟩⟩,[(15278,.height 6),(40222,.vote 1 2),(3142,.vote 3 4),(20294,.vote 5 6),(2235,.successor 2),(6246,.both 3 4),(4011,.successor 4),(8573,.nested 5 6)],0x10000000d1f06d3110000000bf45114b10000000ae96dafd10000000a31b12ac10000000a030cbae1000000077e58c8e100000006e50d985100000005feadc60100000008eed295a1000000077e56ed9100000005840952c1000000047f00fb8100000003bf29eab1000000017fa9c60100000005feb3dc21000000053edeec0100000002ff5b76e1000000023f85570100000003bf2e7e91000000017fad6f81000000017faaf5c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,23,5],⟨[0,1],[]⟩⟩,[(24580,.height 6),(33687,.vote 1 2),(10352,.vote 5 6),(2643,.both 1 2),(10673,.both 3 4),(4944,.successor 4),(13122,.nested 5 6)],0x100000011b56cf9f10000000f5dcdfe3100000014708ab31100000010384e98810000000d708d75710000000a3e8e69b10000000d991da3210000000a3e8a582100000010f5c011a10000000cce285a410000000ae0eb9b6100000007aeecb70100000006670ab481000000028fa1cc010000000b79d46911000000088969348100000005ea383f2100000003d775da210000000946daada1000000066713dc410000000479d71d61000000028fa91f01000000028f99f7a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,23,7],⟨[0,1],[]⟩⟩,[(18042,.height 6),(42507,.vote 1 2),(1637,.vote 3 4),(14778,.vote 5 6),(1940,.both 1 2),(7835,.both 3 4),(3629,.successor 4),(9632,.nested 5 6)],0x10000000cff7fb5a10000000b475f50d10000000e92835a710000000c4586dc0100000009dd43dd710000000784e5d271000000094ee103710000000784eae4e10000000bd2356e11000000096641155100000007725ca98100000005a3baba0100000004b31f5fd100000001e1395c0100000006945920a100000002d1db7ee100000004b331af5100000001e148020100000001e14623e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,23,9],⟨[0,1],[]⟩⟩,[(7073,.height 5),(7073,.height 6),(39995,.vote 1 2),(4266,.vote 2 3),(19849,.vote 3 4),(21744,.vote 5 6)],0x10000000d5cd6dd010000000bc81e77010000000b110aca01000000097c5264010000000b110aca0100000007e799fe0100000007e799fe010000000652e19801000000071d3dcb0100000005888565010000000652e1980100000004be293201000000025f1499010000000194b8660100000004be293201000000032970cc01000000032970cc01000000025f149901000000025f1499010000000194b86601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,23,11],⟨[0,1],[]⟩⟩,[(4560,.height 5),(4560,.height 6),(23924,.vote 1 2),(18915,.vote 2 3),(30067,.vote 3 4),(17973,.vote 5 6)],0x1000000092c53e001000000082767000100000007227a2001000000061d8d400100000007227a20010000000518a060010000000518a060010000000413b38001000000049629f00100000003913d10010000000413b38001000000030ec6a00100000001876350010000000104ece0010000000209d9c00100000001876350010000000104ece001000000000000000,0x4000000002,6⟩,
  ⟨⟨[0,0,1,1,5,23,13],⟨[0,1],[]⟩⟩,[(8812,.height 5),(8812,.height 6),(49359,.vote 1 2),(14745,.vote 3 4),(18271,.vote 5 6)],0x10000000fc1d040010000000dc99638010000000dc99638010000000bd15c30010000000dc996380100000009d922280100000009d922280100000007e0e8200100000008dd05240100000006e4cb1c0100000007e0e8200100000005e8ae180100000002f4570c0100000001f83a080100000003f074100100000002f4570c0100000002f4570c0100000001f83a0801000000000000000,0x6,6⟩,
  ⟨⟨[0,0,1,1,5,23,15],⟨[0,1],[]⟩⟩,[(4822,.height 5),(4822,.height 6),(30548,.vote 1 2),(18576,.vote 2 3),(26013,.vote 3 4),(15218,.vote 5 6)],0x100000009b340e401000000089f562001000000078b6b5c010000000677809801000000078b6b5c01000000056395d401000000056395d401000000044fab100100000004d9a0720100000003c5b5ae01000000044fab1001000000033bc04c01000000019de026010000000113eac401000000019de026010000000113eac401000000000000000,0x8002,6⟩,
  ⟨⟨[0,0,1,1,5,23,21],⟨[0,1],[]⟩⟩,[(13821,.height 5),(13821,.height 6),(53969,.vote 1 2),(4475,.vote 5 6),(1279,.both 1 2),(12636,.wait 3 4 3)],0x10000001321d6049100000010542f3e410000001203b74db10000000f2e789f810000000d8be3d3a10000000a267b46e10000000b8883652100000008bcf65a8100000012ea49d9c10000000ea6ddb5010000000ba7ddbd71000000087927f48100000007b920d6c10000000316d80e010000000aa7d39ff100000007b920d6c100000004f0d47b610000000316d80e010000000316dbd101000000000000000,0x8010,5⟩,
  ⟨⟨[0,0,1,1,5,23,23],⟨[0,1],[]⟩⟩,[(11885,.height 5),(11885,.height 6),(56173,.vote 1 2),(1339,.vote 3 4),(6833,.vote 5 6),(11885,.both 3 4)],0x100000011479dc3a10000000eb88b23310000000fba087e210000000daf7cf4e10000000bde7e5a1100000009366dac110000000a05eeebe100000007fb6362a1000000111818c2310000000d6482cc310000000a7177f58100000007c967478100000006e2a4d4e100000002a810ae0100000006e2a4d4e100000002a810ae0100000002da0cc921000000000000000,0x10020,5⟩,
  ⟨⟨[0,0,1,1,5,23,29],⟨[0,1],[]⟩⟩,[(10409,.height 5),(10409,.height 6),(53513,.vote 1 2),(16182,.vote 3 4),(7272,.vote 5 6),(2215,.both 3 4)],0x100000011e8100e610000000f991cdf110000000fc919d8f10000000d92d9a2210000000f110dc7b10000000ae894e5b10000000b0f41123100000008d900db610000000bcc61dd71000000093025f1f1000000094e6e580100000006fad2c201000000040578786100000002539b9601000000037d69610100000002539b9601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,23,31],⟨[0,1],[]⟩⟩,[(9146,.height 5),(9146,.height 6),(44332,.vote 1 2),(28938,.vote 3 4),(8438,.vote 5 6)],0x1000000105ab4e0010000000e4f5e44010000000e4f5e44010000000c4407a8010000000e4f5e44010000000a38b10c010000000a38b10c01000000082d5a7001000000093305be010000000727af2201000000082d5a7001000000062203d401000000031101ea01000000020b569c01000000020b569c01000000000000000,0x10010,5⟩,
  ⟨⟨[0,0,1,1,5,23,55],⟨[0,1],[]⟩⟩,[(22634,.height 6),(50982,.vote 1 2),(4721,.successor 2),(13192,.both 3 4),(8472,.successor 4)],0x10000001115da3b010000000f311926810000000f310b8ac10000000d9bdbb7010000000c06c3a98100000008dc59d78100000008dc51eac100000007472217010000000d9bc9c9010000000bd055c181000000074719200100000005b1eb8a010000000a47d3c741000000050f20bc01000000032a557d01000000000000000,0x800,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,5,23,63],⟨[0,1],[]⟩⟩,[(23711,.height 6),(57562,.vote 1 2),(18727,.vote 3 4)],0x10000001533046801000000128ca3db01000000128ca3db010000000fe6434e01000000128ca3db010000000d3fe2c1010000000d3fe2c1010000000a998234010000000d3fe2c1010000000a998234010000000a9982340100000007f321a70100000007f321a701000000054cc11a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,29,2],⟨[0,1],[]⟩⟩,[(8864,.height 5),(8864,.height 6),(41736,.vote 1 2),(40536,.vote 5 6)],0x10000000dde6a40010000000be33680010000000ae59ca00100000009e802c0010000000dde6a400100000009e802c00100000008ea68e00100000007eccf000100000008ea68e00100000007eccf000100000006ef35200100000005f19b400100000002f8cda00100000001fb33c00100000005f19b400100000004f401600100000003f667800100000003f667800100000002f8cda00100000002f8cda00100000001fb33c001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,3],⟨[0,1],[]⟩⟩,[(9163,.height 5),(9163,.height 6),(42330,.vote 1 2),(39344,.vote 5 6)],0x10000000e562d6e010000000c49ddcc010000000b43b5fb010000000a3d8e2a010000000e562d6e010000000a3d8e2a01000000093766590100000008313e8801000000093766590100000008313e8801000000072b16b7010000000624eee6010000000312777301000000020c4fa201000000051ec7150100000004189f440100000004189f440100000003127773010000000312777301000000020c4fa201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,5],⟨[0,1],[]⟩⟩,[(1174,.height 0),(31944,.height 6),(9676,.vote 1 2),(26436,.vote 5 6),(15972,.both 1 2),(14798,.nested 5 6)],0x100000014d7a72b0100000012ed19b0410000001df09055c100000013c42d4601000000174bef78810000000fa1bcf38100000018d36b40410000000fc8687b8100000018d36b40410000000fc8687b81000000138a2c30610000000bcca3b1010000000994c0362100000003d51a1c01000000103c67ad810000000844def2010000000d541cec410000000633a735810000000d541cec410000000633a7358100000009f56aea6100000004226f790100000003d5194281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,29,7],⟨[0,1],[]⟩⟩,[(10549,.height 5),(10549,.height 6),(53158,.vote 1 2),(25744,.vote 5 6)],0x100000010815492010000000e25b634010000000cf7e705010000000bca17d60100000010815492010000000bca17d6010000000a9c48a701000000096e7978010000000a9c48a701000000096e7978010000000840aa49010000000712db1a0100000003896d8d01000000025b9e5e0100000004b73cbc0100000003896d8d0100000003896d8d01000000025b9e5e01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,29,9],⟨[0,1],[]⟩⟩,[(6611,.height 5),(17654,.height 6),(28108,.vote 1 2),(24742,.vote 5 6),(812,.successor 0),(5647,.both 1 2),(6684,.gap 1 3),(4835,.nested 2 3),(4908,.nested 5 6)],0x10000000e3ea77d710000000cd1fb90e10000001061a975610000000aaefeb10100000017279002210000000e6d1c96e1000000120b1b6e910000000b6553f0010000000e3ea9b861000000088bfef4010000000e3ea9eb71000000088bfef401000000071f55757100000002d954fc010000000bc23c122100000005e11da2e1000000097f1c7a910000000445ff7a01000000071f55757100000002d954fc0100000002d955c861000000000000000,0x100002,6⟩,
  ⟨⟨[0,0,1,1,5,29,11],⟨[0,1],[]⟩⟩,[(8729,.height 5),(8729,.height 6),(35438,.vote 1 2),(20077,.vote 2 3),(18298,.vote 5 6),(8729,.nested 2 3)],0x10000000ced09a5c10000000b37feb681000000084ac7658100000007510a4a8100000012890901010000000c31bbd18100000008c7a5f30100000007cde8d80100000006d42bbd0100000005da6ea20100000006d42bbd0100000005da6ea20100000002ed37510100000001f37a360100000006574d2f8100000002ed37510100000001f37a3601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,13],⟨[0,1],[]⟩⟩,[(21942,.height 5),(5741,.height 6),(60252,.vote 1 2),(11969,.vote 5 6),(97,.both 1 2)],0x100000013cfa039c100000010ba968b910000000dc06768810000000da892120100000013d4472ce10000000da36d9ba10000000aa56864b10000000a908db9010000000aa56864b10000000a908db901000000078a6960e1000000077889600100000001546b5941000000014880ae01000000076a315c11000000075b4c060100000004f372af4100000004e78804010000000005f555a1000000000000000,0x2,4⟩,
  ⟨⟨[0,0,1,1,5,29,15],⟨[0,1],[]⟩⟩,[(9781,.height 5),(9781,.height 6),(56807,.vote 1 2),(23632,.vote 5 6)],0x10000000f4db692010000000d1e0a34010000000c063405010000000aee5dd6010000000f4db692010000000aee5dd60100000009d687a70100000008beb1780100000009d687a70100000008beb1780100000007a6db4901000000068f051a010000000347828d01000000022fac5e010000000347828d01000000022fac5e01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,29,21],⟨[0,1],[]⟩⟩,[(73,.height 5),(16287,.height 6),(41231,.vote 1 2),(21104,.vote 3 4),(21237,.vote 5 6),(68,.both 1 2)],0x100000010671837c10000000e951ea7010000000cdb1013410000000cc84432010000000e994bf5810000000af0991881000000092ec254c1000000092023c201000000092ec254c1000000092023c20100000007589b7581000000074c138a0100000003ac4db70100000003a3f31a01000000000dec68c10000000006440101000000000a714da100000000042d560100000000042d4e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,23],⟨[0,1],[]⟩⟩,[(13660,.height 5),(4082,.height 6),(48374,.vote 1 2),(33884,.vote 3 4)],0x10000000ecacaf2010000000ccf30a8010000000b485fd4010000000ad3965e010000000ccf30a80100000008d7fc140100000007512b400100000006dc61ca0100000007512b400100000006dc61ca01000000055590f60100000004e0c78001000000015e5c620100000000e992ec010000000494727c01000000030da1a801000000000000000,0x40020,5⟩,
  ⟨⟨[0,0,1,1,5,29,29],⟨[0,1],[]⟩⟩,[(24569,.height 5),(4635,.height 6),(70778,.vote 1 2),(19,.both 1 2)],0x1000000149ca82f410000001159b516b10000000e1c048d810000000e17597201000000149d9176a10000000e165794e10000000ad7e6ae110000000ad3d0f6010000000ad7e6ae110000000ad3d0f6010000000793c8cea10000000790487a01000000010b8d0fc1000000010937820100000005802f03c1000000057dd9760100000000012ac6e1000000000000000,0x2,4⟩,
  ⟨⟨[0,0,1,1,5,29,31],⟨[0,1],[]⟩⟩,[(9152,.height 5),(4565,.height 6),(24424,.vote 0 1),(61159,.vote 1 2),(700,.vote 5 6)],0x10000000a14f16f81000000088c7f208100000007a99a690100000007040cd1810000000a14f16f8100000007040cd1810000000621281a01000000057b9a82810000000621281a01000000057b9a82810000000498b5cb0100000003f32833810000000187d12d010000000105361e01000000020bae8001000000000000000,0x18086,5⟩,
  ⟨⟨[0,0,1,1,5,29,61],⟨[0,1],[]⟩⟩,[(25793,.height 6),(74157,.vote 1 2),(50,.both 1 2)],0x10000001428fa3481000000114891c2210000000e7477c3610000000e69b7df01000000142b6018c10000000e671148410000000b90fd0fc10000000b87c64c010000000b90fd0fc10000000b87c64c0100000008ad825c2100000008a5d4b90100000005ca07a88100000005c3e326010000000003124141000000000000000,0x2,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,5,29,63],⟨[0,1],[]⟩⟩,[(27835,.height 6),(72165,.vote 1 2)],0x100000015c68f670100000012aa31c60100000012aa31c6010000000f8dd4250100000015c68f67010000000f8dd425010000000f8dd425010000000c717684010000000f8dd425010000000c717684010000000c71768401000000095518e301000000095518e3010000000638bb4201000000000000000,0x2,4⟩,
  ⟨⟨[0,0,1,1,5,31,2],⟨[0,1],[]⟩⟩,[(16406,.height 6),(45761,.vote 1 2),(30542,.vote 5 6),(7291,.nested 5 6)],0x10000000e42bc9f810000000c393545410000000b9cc29c810000000a2fadeb010000000dda702f010000000a2fadeb0100000009ad4e5e6100000008262690c100000009ad4e5e6100000008262690c100000007bdda2041000000061c9f36810000000209908201000000061c7a97810000000517bb7e410000000412fc65010000000412fc6501000000030e3d4bc1000000030e3d4bc100000002097e3281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,3],⟨[0,1],[]⟩⟩,[(16931,.height 6),(46063,.vote 1 2),(29482,.vote 5 6),(7525,.nested 5 6)],0x10000000e4be809010000000c9d545fc10000000bfbdc50810000000a831b57010000000e4be809010000000a831b570100000009fc8c9fa10000000868e24e4100000009fc8c9fa10000000868e24e4100000007fd3ceec1000000064ea94581000000021a37340100000005419329c1000000043475bb01000000043475bb010000000327584c410000000327584c41000000021a3add81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,5],⟨[0,1],[]⟩⟩,[(28829,.height 6),(23801,.vote 1 2),(21745,.vote 5 6),(12813,.wait 1 2 1),(12813,.nested 5 6)],0x10000001317b6e201000000114d7e32010000001a2d9917e100000011e63e330100000015082a54410000000e51c9298100000015d0a9f0710000000e51cafe4100000015d0a9f0710000000e51cafe410000001173bac9010000000abd57c98100000003947160010000000da60c47e10000000728ea13010000000b1355d071000000055eaf8e410000000b1355d071000000055eaf8e4100000008809f59010000000394750981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,7],⟨[0,1],[]⟩⟩,[(18976,.height 6),(46914,.vote 1 2),(25677,.vote 5 6),(8434,.nested 5 6)],0x10000000fb587b8010000000d969f58010000000d6e67ef010000000bc825ca010000000f8d504f010000000b4f7f8f010000000b31560041000000096cea4c810000000b31560041000000096cea4c8100000008f44411810000000711aecf01000000025b37d40100000004b67e4e010000000388deba810000000388deba81000000025b3f2701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,9],⟨[0,1],[]⟩⟩,[(20787,.height 6),(38093,.vote 1 2),(473,.vote 2 3),(22170,.vote 5 6),(9239,.nested 2 3),(9239,.nested 5 6)],0x1000000104300c2810000000e325d56c10000000b9d8a324100000009adf6d361000000173b4056810000000f7cd1e5810000000ce7fec1010000000a53311ac100000009adf6d36100000007be5df6410000000a53311ac100000007be6374810000000294c828010000000ce81fb68100000007be796d810000000529a6490100000003df3cb6c100000003df3cb6c10000000294d32481000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,11],⟨[0,1],[]⟩⟩,[(14806,.height 6),(36906,.vote 1 2),(18556,.vote 2 3),(16571,.vote 5 6),(6580,.nested 2 3),(6580,.nested 5 6)],0x10000000b954754010000000a1cbd49010000000826b2560100000006e510b081000000102dd880010000000b0800560100000008bbb41681000000075ab2370100000006cd88850100000005840ed10100000006fc9189010000000584077e0100000001d6b20c010000000583ea320100000002c1f5190100000001d6a36601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,13],⟨[0,1],[]⟩⟩,[(11472,.height 5),(11472,.height 6),(60841,.vote 1 2),(16214,.vote 5 6)],0x100000011f30820010000000f629940010000000f629940010000000cd22a600100000011f30820010000000cd22a60010000000cd22a60010000000a41bb80010000000cd22a60010000000a41bb80010000000a41bb800100000007b14ca00100000002906ee0010000000520ddc00100000003d8a6500100000003d8a6500100000002906ee001000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,31,15],⟨[0,1],[]⟩⟩,[(13728,.height 6),(45908,.vote 1 2),(16890,.vote 2 3),(17372,.vote 5 6),(6101,.nested 5 6)],0x10000000c9d6305c10000000b14a025c1000000099a6907010000000818ec07a10000000b40436981000000082ebda9810000000818ec07a100000006d19e0d4100000008031a65c1000000067a5785c1000000067a5785c1000000051d37e98100000001b46ba201000000028e90f84100000001b460a581000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,31,21],⟨[0,1],[]⟩⟩,[(6350,.height 5),(10696,.height 6),(44601,.vote 1 2),(23274,.vote 3 4),(15079,.vote 5 6)],0x10000000fb9dc1e010000000dd22b7c010000000dd22b7c010000000bea7ada010000000dd22b7c010000000a02ca38010000000a02ca3801000000081b1996010000000a02ca3801000000081b199601000000081b199601000000063368f401000000026407b00100000002d6b328010000000221065e010000000221065e01000000016b599401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,23],⟨[0,1],[]⟩⟩,[(9822,.height 5),(9822,.height 6),(58322,.vote 1 2),(10104,.vote 3 4),(11931,.vote 5 6)],0x1000000107f3694010000000e4d31a0010000000eddbb94010000000cabb6a0010000000f5e22ac010000000afa18c4010000000afa18c40100000008c813d0010000000afa18c40100000008c813d00100000008c813d00100000006960edc01000000023204f401000000034b076e01000000023204f401000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,31,29],⟨[0,1],[]⟩⟩,[(9507,.height 5),(2355,.height 6),(27340,.vote 0 1),(60798,.vote 1 2)],0x1000000087b005e010000000727a07c010000000727a07c0100000005d4409a01000000087b005e0100000005d4409a0100000005d4409a010000000480e0b80100000005d4409a010000000480e0b8010000000480e0b801000000032d80d6010000000086c11201000000032ffe0b01000000021ffeb201000000000000000,0x18086,5⟩,
  ⟨⟨[0,0,1,1,5,31,31,2],⟨[0,1],[]⟩⟩,[(17106,.height 7),(27399,.vote 1 2),(13146,.vote 5 6),(21036,.vote 6 7),(5609,.both 1 2),(5609,.nested 5 6),(10095,.nested 6 7)],0x10000000ffe0bac810000000e78b4209100000010ffd131b10000000da202fe41000000107aa50a210000000c78a6e4e10000000e9c2c57610000000b706669010000000e9c2c57610000000b706669010000000c38877d210000000966e8368100000004b372468100000003eaf310e100000001912c320100000008282eb281000000076b6d3f91000000075d5236410000000633f61ce100000005f44bba0100000005f44bba0100000004b363a081000000019119e28100000001912fdb81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,31,3],⟨[0,1],[]⟩⟩,[(7186,.height 5),(12934,.height 7),(31120,.vote 1 2),(13697,.vote 5 6),(21560,.vote 6 7),(7756,.both 1 2),(5748,.nested 6 7)],0x10000001025db3f010000000efd8acbc1000000132c8c5d410000000e74811a010000001199d61c810000000cd952658100000010613faae10000000c0bc0eb0100000010613faae10000000c0bc0eb010000000d95f2f88100000009a300bc0100000004d1805e010000000403f72e01000000019b2fac0100000007c33445c10000000807c26a01000000066c93b581000000066c9a1101000000066c9a110100000004d171b801000000019b210601000000019b2fac01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,5,31,31,5],⟨[0,1],[]⟩⟩,[(11581,.height 5),(20846,.height 7),(22684,.vote 1 2),(14778,.vote 5 7),(20846,.wait 1 2 1),(9265,.nested 6 7)],0x1000000136a0b3ce1000000121eb575e1000000203c762be100000014b564ad61000000173769ae610000000f8809e7e10000001b1445f40100000010d36183a10000001b1445f40100000010d36183a100000015ec15bc210000000cf15e59e10000000678b176e100000007c402aa010000000296ab8e0100000015e1c7f3e10000000ba60c3c610000001204ed8301000000090f5ed9a10000001204ed8301000000090f5ed9a10000000e281312210000000678b176e10000000296af37810000000296ab8e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,31,7],⟨[0,1],[]⟩⟩,[(8339,.height 5),(15010,.height 7),(29536,.vote 1 2),(10633,.vote 5 6),(14801,.vote 6 7),(15010,.wait 1 2 1),(6671,.nested 6 7)],0x10000000fc302f3a10000000ed46e4aa1000000186f54e8e100000010b193f321000000127fdf6e210000000cf744f8a100000014d097f5610000000de5d7cce100000014d097f5610000000de5d7cce10000001131db01e10000000b1a1ba6a10000000597784c8100000004a8e74d0100000001dd2952010000000951c39d8100000007749c204100000007749c2041000000059774a30100000001dd25a88100000001dd295201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,31,9],⟨[0,1],[]⟩⟩,[(9714,.height 5),(17484,.height 7),(18768,.vote 1 2),(14217,.vote 5 6),(14562,.vote 6 7),(17484,.gap 1 3),(7771,.nested 6 7)],0x10000001048a1ccc10000000f32b656c1000000141543f0c10000000e1cc64ce10000001dd9cca8c1000000138a48b781000000186cd6518100000010488f7d4100000012053c28c10000000bf0f3f4c1000000143100c5410000000d06d64301000000068363ce81000000056d86fe81000000022bc84601000000131b4316010000000adb279f810000000fbdb5398100000008af5288410000000c97c3d04100000006837d7101000000022bd34281000000022bd6ec01000000000000000,0x800800,5⟩,
  ⟨⟨[0,0,1,1,5,31,31,11],⟨[0,1],[]⟩⟩,[(7627,.height 5),(13729,.height 7),(31161,.vote 1 2),(13905,.vote 5 6),(16445,.vote 6 7),(8232,.both 1 2),(2800,.gap 1 3),(6102,.nested 6 7)],0x10000000f8c2968010000000e7619b481000000143cf944810000000e227c65c1000000134ee996010000000da373cc01000000122b1ab7010000000cc9398e81000000114d02a2c10000000bd1b7bd810000000f0bcffe810000000a3a947201000000051d4a390100000004430d150100000001b46ba20100000006d1c5440100000006d1c0d781000000051d518c0100000001b472f50100000001b46ba201000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,1,5,31,31,13],⟨[0,1],[]⟩⟩,[(9935,.height 5),(17884,.height 7),(21266,.vote 1 2),(13189,.vote 5 6),(11894,.vote 6 7),(17884,.both 1 2),(7948,.nested 6 7)],0x10000001335dab181000000123f3813410000001d141f3ac1000000136bf8b50100000016a28684010000000fd447a701000000195746526100000010a556198100000018c92743e10000001033a3a78100000014efe1bf010000000d50946f8100000006a991fa01000000058d48e08100000002388ae00100000010779bb0e100000008e1f0e8010000000d2c7c8d8100000006a974ae0100000002387c3a0100000002387c3a01000000000000000,0x20080,5⟩,
  ⟨⟨[0,0,1,1,5,31,31,15],⟨[0,1],[]⟩⟩,[(8296,.height 5),(14933,.height 7),(27020,.vote 1 2),(13758,.vote 5 6),(14423,.vote 6 7),(14933,.both 1 2),(6637,.nested 6 7)],0x1000000100c8178810000000f3e8ea291000000182a434cb10000001039ac262100000012e8853d610000000d39bd272100000014b444c0c10000000de84aefc1000000149c8865e10000000d89598441000000111ea066610000000b203bf30100000005901df98100000004a2c0980100000001dab37001000000076ad6e7c1000000059021a30100000001dab7198100000001dab37001000000000000000,0x400,5⟩,
  ⟨⟨[0,0,1,1,5,31,31,21],⟨[0,1],[]⟩⟩,[(9949,.height 5),(17909,.height 7),(22731,.vote 1 2),(13465,.vote 5 6),(10077,.vote 6 7),(17909,.both 1 2),(7960,.nested 6 7)],0x1000000131f180d3100000012281c5a410000001d21068b31000000137569b30100000016743120610000000fa381242100000018d483aaa1000000103bec04010000001962d9a7a100000010adca680100000014f9df2e210000000d57d5200100000006abea9001000000058f3743010000000239494e01000000107db46fa100000008e549d7010000000d315e9d2100000006abf93601000000023957f4010000000239494e01000000000000000,0x10080,5⟩,
  ⟨⟨[0,0,1,1,5,31,31,23],⟨[0,1],[]⟩⟩,[(8616,.height 5),(15509,.height 7),(27927,.vote 1 2),(13276,.vote 5 6),(12270,.vote 6 7),(15509,.both 1 2),(6893,.nested 6 7)],0x1000000108f29b7710000000fb94535810000001918e1c8b100000010d9e3c6210000001371edbfa10000000d8b08596100000015680fb7e10000000e0f0444410000001580b672c10000000e719f2fc100000011c7acce610000000b8e18f30100000005c70c798100000004d087580100000001ed02f00100000007b414e7c100000005c710230100000001ed06998100000001ed02f001000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,1,5,31,31,29],⟨[0,1],[]⟩⟩,[(9346,.height 5),(9346,.height 6),(9346,.height 7),(32658,.vote 1 2),(12471,.vote 5 6),(8141,.vote 6 7),(18692,.both 1 2)],0x1000000123791ebc100000011537c3d010000001ca97b67c100000012cd0aac0100000015cfa9c3810000000eee17028100000018684394210000000faade3a0100000018684394210000000faade3a0100000014270bc0810000000c88b1c801000000064458e4010000000538f4be010000000216c84c010000000cd74eb681000000064458e4010000000216c84c010000000216c84c01000000000000000,0x10002,6⟩,
  ⟨⟨[0,0,1,1,5,31,31,31],⟨[0,1],[]⟩⟩,[(8407,.height 5),(8407,.height 6),(8407,.height 7),(36595,.vote 1 2),(12415,.vote 5 6),(8955,.vote 6 7),(16814,.both 1 2)],0x100000010630477210000000f95d93d8100000019c847892100000010e978ba01000000139eab08410000000d6e14dcc100000015f47ef7710000000e17e49b0100000015f47ef7710000000e17e49b010000001220b665c10000000b46507c0100000005a3283e0100000004b2a1890100000001e10d6a0100000005a3283e0100000001e10d6a0100000001e10d6a01000000000000000,0x10002,6⟩,
  ⟨⟨[0,0,1,1,5,31,31,63],⟨[0,1],[]⟩⟩,[(2564,.height 5),(3618,.height 6),(3618,.height 7),(27533,.vote 0 1),(62667,.vote 1 2)],0x100000007bec3e40100000006a6628c0100000006a6628c01000000058e01340100000007bec3e401000000058e013401000000058e01340100000004759fdc01000000058e01340100000004759fdc0100000004759fdc01000000035d3e840100000002058f1e0100000001c93faa0100000000cf060c0100000000cf060c01000000000000000,0x70086,6⟩,
  ⟨⟨[0,0,1,1,5,31,31,95],⟨[0,1],[]⟩⟩,[(29583,.height 7),(22520,.vote 1 2),(14087,.vote 5 6),(8452,.wait 1 2 1),(16905,.nested 5 6),(8452,.successor 6)],0x100000019309259c100000016d40248c10000001c21ba674100000015b9dd47c10000001aa05aa8c100000013d63cafc1000000184f1a9481000000126b7ceac1000000184f1a9481000000126b7ceac1000000147c7ac1c10000001087d6d4810000000715a18d010000000bced4e8e100000004b920220100000004b923cb81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,31,127],⟨[0,1],[]⟩⟩,[(25507,.height 7),(70854,.vote 1 2),(3639,.vote 5 6)],0x1000000176a42078100000014907f2e8100000014907f2e8100000011b6bc5581000000176a42078100000011b6bc558100000011b6bc55810000000edcf97c8100000011b6bc55810000000edcf97c810000000edcf97c810000000c0336a381000000088d488b01000000088d488b0100000005b385b201000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,5,31,63,2],⟨[0,1],[]⟩⟩,[(20602,.height 7),(34042,.vote 1 2),(36200,.vote 6 7),(9156,.nested 6 7)],0x100000014775cdb0100000011e8722a010000001123fac1010000000f5987790100000013f46295010000000f598779010000000eb5cea1810000000cca9cc8010000000eb5cea1810000000cca9cc8010000000c47a282010000000a3bb2170100000007acc76601000000028ef2040100000008f41bc90100000007acaa1a010000000665386b010000000665386b01000000051dc6bc01000000051dc6bc0100000003d6550d01000000028ee35e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,63,3],⟨[0,1],[]⟩⟩,[(20890,.height 7),(33933,.vote 1 2),(35892,.vote 6 7),(9285,.nested 6 7)],0x1000000143bc656c1000000122884c081000000116148b9410000000f90707ac1000000143bc656c10000000f90707ac10000000eea691f610000000cf85c35010000000eea691f610000000cf85c35010000000c738985810000000a6047ef4100000007c833a98100000002980b1e0100000007c8584881000000067c4991c1000000067c4991c100000005303adb0100000005303adb0100000003e42c244100000002981d6d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,63,5],⟨[0,1],[]⟩⟩,[(20947,.height 7),(39398,.vote 1 2),(20609,.both 1 2),(19046,.nested 6 7)],0x100000009bdb7f9f100000009df62d5c10000001914d48d710000000eca6811810000000ed1515f6100000009755ec62100000014f8d23d810000000beae1640100000014f8d23d810000000beae1640100000010dccfeda1000000090b5ab681000000062bd40901000000006cc6ae010000001761b9d5710000000d4db0b081000000137c1adc810000000aa48d5a01000000137c1adc810000000aa48d5a010000000f967be3a100000007fb6a0381000000055246ad01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,63,7],⟨[0,1],[]⟩⟩,[(23536,.height 7),(26821,.vote 1 2),(28721,.vote 6 7),(10461,.wait 1 2 1),(10461,.nested 6 7)],0x100000012827643c1000000110c621ac1000000176af1a16100000011891fb2c10000001417c85a010000000e9ce5114100000014007abed10000000e9cee390100000014007abed10000000e9cee3901000000109603dc410000000bb0bcbf4100000008c48b458100000002ec285201000000074e9293c100000005d875430100000005d8754301000000046257f24100000002ec3aa181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,63,9],⟨[0,1],[]⟩⟩,[(26509,.height 7),(32632,.vote 1 2),(17296,.vote 6 7),(11782,.gap 1 3),(11782,.nested 6 7)],0x100000013c0248f01000000121accca01000000156583a7010000000fa2caf7410000001a5f74cd8100000013c02f8b81000000170ae6688100000010757c580100000012ed81d4410000000d2ac57b010000001317a83c010000000d2ac9248100000009e015f101000000034aaf8a010000000e27abe981000000083ac928810000000b8580058100000006956dba010000000937999e0100000004f0124b81000000034ab6dd01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,63,11],⟨[0,1],[]⟩⟩,[(14776,.height 7),(65276,.vote 1 2),(7200,.vote 6 7),(12748,.nested 6 7)],0x10000000d14cc7b010000000b6e0dd3010000000b31444d010000000999b806810000000dcb290d010000000a7dabbd010000000999b80681000000087bbecc01000000096c20e20100000007c5623a0100000007c5623a010000000679d1db010000000477e4ea0100000000740b080100000008e7852101000000071f9db4010000000557b64701000000038fceda01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,63,13],⟨[0,1],[]⟩⟩,[(27177,.height 7),(31116,.vote 1 2),(17549,.vote 6 7),(12079,.wait 1 2 1),(12079,.nested 6 7)],0x1000000150924310100000013592f23010000001b0a56c12100000013679ad92100000017338c710100000010dfa306c100000017f097411100000010dfa88501000000171899faf10000001032dde68100000013d3a7d3410000000d7fb8eac10000000a1fc95081000000035fea1c010000000c20e3df1100000006bfea310100000009b3e97f41000000050fefa4c1000000035ff51881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,63,15],⟨[0,1],[]⟩⟩,[(23716,.height 7),(35882,.vote 1 2),(19322,.vote 6 7),(10540,.wait 1 2 1),(10540,.nested 6 7)],0x1000000125b70a40100000010e278bc01000000176679b08100000010ef01f681000000143f35a4010000000eb9991701000000142799e2c10000000eb991c4010000001401e83a410000000e22cb220100000010b677df010000000bc7a9470100000008d5c0ca0100000002f1efd00100000005e3c25401000000046ad1bf0100000002f1e12a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,63,21],⟨[0,1],[]⟩⟩,[(27302,.height 7),(31730,.vote 1 2),(16699,.vote 6 7),(12134,.wait 1 2 1),(12134,.nested 6 7)],0x100000015050e0c810000001353184c810000001b2a254941000000137e79a54100000016f8208981000000109cc47f010000001733c652610000001045f6d101000000180cbf5da100000010f38ada0100000013eafb64810000000d8fa303810000000a2bbb2d010000000363eb80010000000c2f071da100000006c7c85a0100000009bf38e4810000000515d643810000000363e42d01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,63,23],⟨[0,1],[]⟩⟩,[(24469,.height 7),(35490,.vote 1 2),(18291,.vote 6 7),(10875,.wait 1 2 1),(10875,.nested 6 7)],0x100000012d6ad1a410000001151bfac410000001824b21e210000001178a233a10000001495f734c10000000ee378158100000014a48b2b910000000e95ad888100000014cb6f87b10000000f313ef901000000113e51cbc10000000c2765f1c1000000091d8cea810000000309dadc010000000613ae6501000000048ec2cbc10000000309d73281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,63,29],⟨[0,1],[]⟩⟩,[(26573,.height 7),(38927,.vote 1 2),(10880,.vote 6 7),(11810,.wait 1 2 1),(11810,.nested 6 7)],0x1000000145937920100000012b2d821010000001a382554c100000012cefcb801000000165b1ed181000000102b36ac0100000016952cad210000000fd6ba410100000016952cad210000000fd6ba41010000001362d507810000000d32f08b8100000009e6355301000000034cbee201000000097c98618100000004f3135681000000034cb78f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,63,31],⟨[0,1],[]⟩⟩,[(24550,.height 7),(42042,.vote 1 2),(11586,.vote 6 7),(10911,.wait 1 2 1),(10911,.nested 6 7)],0x100000012cca078810000001146697381000000181f2457e100000011606b2a8100000014a7692cc10000000ef016108100000014b60981510000000ea209988100000014b60981510000000ea2099881000000114ceeaac10000000c31b2a9c10000000925467481000000030c6e0a0100000004929f90c1000000030c6a6081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,31,63,63],⟨[0,1],[]⟩⟩,[(12721,.height 6),(12721,.height 7),(53958,.vote 1 2),(7880,.vote 6 7),(12721,.both 1 2)],0x1000000120bee92c100000010babb48910000001861a2be7100000010f5a18501000000146e08dfe10000000e533af0a100000014c6623a810000000e1dbabf0100000014c6623a810000000e1dbabf01000000112b21b6a10000000b45d3f901000000086ded330100000002d7e6c60100000002d7e6c601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,1,5,31,63,127],⟨[0,1],[]⟩⟩,[(24903,.height 7),(75097,.vote 1 2)],0x10000001643d82801000000137b5d2301000000137b5d230100000010b2e21e010000001643d8280100000010b2e21e0100000010b2e21e010000000dea67190100000010b2e21e010000000dea6719010000000dea6719010000000b21ec14010000000859710f010000000590f60a01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,7,2,2],⟨[0,1],[]⟩⟩,[(8659,.height 6),(56433,.vote 0 1),(1041,.vote 2 3),(10068,.vote 4 5),(12007,.vote 5 6),(4031,.nested 4 5),(5241,.nested 5 6),(2520,.slope 3 4)],0x100000006d12f45e100000005972152e100000005127e3ee1000000045d135fe1000000053966448100000004ed3d328100000004689a1e8100000003fb484781000000035174a1e100000002175e7181000000033cc11a310000000275b1c84100000001a8a123a1000000022be3bd4100000001a8a123a100000001a8b8070100000000c3945c01000000036113a7e10000000288cfe2e100000001b08c1de10000000240b5f08100000001b08b3381000000016881bbe1000000009035b981000000016858890100000000d82fa0c1000000004806b88100000000d82fa0c100000000901fc0810000000090321001000000000000000,0x3ce5a3a0f4ccc03eeb11080,8⟩,
  ⟨⟨[0,0,1,1,7,2,3],⟨[0,1],[]⟩⟩,[(5982,.height 6),(45141,.vote 0 1),(2457,.vote 2 3),(18734,.vote 4 5),(25437,.vote 5 6),(16,.successor 2),(434,.both 3 4),(707,.nested 4 5),(1093,.both 5 6)],0x10000000574b2916100000004c5dd5bc100000004b0b9eb01000000040fb0f96100000004de25fd91000000044de63e210000000438c2cd6100000003a50e346100000002a35b2a210000000253611661000000025dc49ff100000001bc46f561000000019447e061000000015ef889010000000151a30fa10000000151aa62a1000000011c59002100000000baaa6aa1000000008556de91000000006aaebdb100000000500334010000000042adb931000000001aaf1621000000006a9ec1810000000042a127410000000027f90661000000001aa507c1000000001aa8b141000000000000000,0x1fb6b3a701c000702edf79d21ac86f2000,9⟩,
  ⟨⟨[0,0,1,1,7,2,5,2],⟨[0,1],[]⟩⟩,[(11631,.height 7),(185,.vote 3 4),(29683,.vote 4 5),(18830,.vote 5 6),(15661,.vote 6 7),(2914,.both 3 4),(4662,.nested 4 5),(7257,.both 5 6),(9177,.both 6 7)],0x10000000be9846e410000000a5ef9d7c10000000a112ba141000000091ee89aa100000008b769e14100000008129825a100000007cfe764a100000006fdfb3fc100000005f1817d21000000043203030100000007698232f10000000638789ec1000000054665dd81000000043a146201000000037ef87e71000000037f01a631000000021902628100000005ed7e107100000005466e019100000003f76e0161000000037eff472100000003258717c100000001bf873e11000000032d67f3b100000001bf7a3b9100000001bf83635100000000b303c6a10000000810efa9d100000006dfe6f6a100000005f9579cd100000004ed0727d10000000431ec2541000000037ef445f10000000218f7af21000000049d73187100000003c5eb6791000000032d5a89a10000000221090e2100000001bf6f0de100000001bf7835a100000000b2fad5410000000386e9b2710000000218fba58100000001bf8130d100000000b30204a100000001c764a6e100000000b2f79c4100000000b2feef41000000000000000,0x1fd001d68b8e452241800000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,5,3],⟨[0,1],[]⟩⟩,[(10985,.height 7),(419,.vote 3 4),(29919,.vote 4 5),(21571,.vote 5 6),(14430,.vote 6 7),(2752,.both 3 4),(4403,.nested 4 5),(6854,.both 5 6),(8668,.both 6 7)],0x10000000b22a9e84100000009d27d3ee100000009890199a100000008a7b10621000000083b799d01000000079fce7b010000000760d23681000000069a8d89c1000000059cf7741100000003f655e0c100000006e376839100000005e7d33a110000000505d138a100000003fdf0db51000000034d3949f1000000034d3dddd100000001fb26064100000005a10298210000000505ddcfc100000003befe5d01000000034d43c7e100000002f8bab4e100000001a6a29611000000030aa5908100000001a694e88100000001a6997c6100000000a908eb81000000068550a56100000005af08e26100000004a726574100000003f669dbc1000000034d583bd100000001fb3b1e4100000003983401d1000000030ab676210000000202d618d100000001a6a2fd3100000001a6a7911100000000a9142f41000000035f423d0100000001fb2d4e0100000001a6a5c5b100000000a912bfc100000001b8935da100000000a907ce8100000000a90b7801000000000000000,0x4000180051938486a106000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,7,2,5,5],⟨[0,1],[]⟩⟩,[(11967,.height 7),(28396,.vote 4 5),(22323,.vote 5 6),(12625,.vote 6 7),(3167,.both 3 4),(5068,.nested 4 5),(7888,.both 5 6),(8567,.nested 6 7)],0x10000000c6691a5610000000ae2037a910000000b1c68d1d100000009e1410d31000000094921fb910000000875af8f7100000008a7bd47f100000007999a2fe10000000675b66fb1000000048f57e7010000000785247f210000000661daf95100000005b33699e10000000447a7d52100000003ccd71a9100000003ccc4cb110000000247ada681000000060ecdb92100000005b321062100000004455d3c4100000003ccc51f71000000036b6f0a9100000001e65b7881000000036b85282100000001e66de67100000001e65b96f100000000c28cb001000000074fa961d10000000675c7f531000000053c442ff1000000048f676fe100000003ccca07b10000000247b1d701000000036b9089e100000001e677629100000001e665131100000000c294468100000004455847d100000003ccc0fe7100000002933d39310000000247aa9c6100000001e657577100000000c2894a0100000001e669c57100000000c298086100000000c2896261000000000000000,0x8001000ccc319500000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,5,7],⟨[0,1],[]⟩⟩,[(9703,.height 7),(1105,.vote 3 4),(31159,.vote 4 5),(24079,.vote 5 6),(16058,.vote 6 7),(2172,.both 3 4),(3475,.nested 4 5),(5409,.both 5 6),(6840,.both 6 7)],0x10000000a1209ada100000008dcc54b5100000008c4563d910000000800066821000000079fc3653100000006f1c3d0a100000006dcd257210000000622c7d121000000053d18877100000003d1fa13e100000006635a63010000000570cade8100000004c98484b100000003bb40adf1000000032ef98c41000000032efe202100000002069396a10000000504323c410000000470c69521000000035c5d7f0100000002e505ef5100000002b1213731000000019780b4c100000002e089624100000001977d9a410000000197822e2100000000c096d501000000049d5fa9a100000003206c7d21000000029b089df100000001903594e10000000287c005b1000000014d8077c1000000014d850ba1000000008565eca100000002ca7aed7100000001903ab741000000014d89ce61000000008569bba1000000017cf29861000000008567400100000000856ae981000000000000000,0x1002005199c235190c0000000010000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,2,5,9],⟨[0,1],[]⟩⟩,[(8574,.height 7),(7188,.vote 3 4),(33025,.vote 4 5),(25133,.vote 5 6),(14744,.vote 6 7),(1868,.nested 4 5),(3915,.both 5 6),(5553,.both 6 7)],0x100000009f812618100000008ed2c8e9100000008e93ebe210000000852acd6b1000000081f8561810000000734f9afc100000007319b8f6100000006324f6cc100000003f962feb100000003dd5743c100000005914e3f9100000004c934a9910000000414c3d34100000003f85b288100000003387d2271000000024161a151000000020dfb34c1000000044a3716a1000000043094a9610000000379adc7e100000002ea45d8b10000000214e0e191000000019c441fe1000000025cfefed1000000019c48a801000000010ef8bdd100000000c4379fa1000000044a6f436100000003c1ff617100000003bea14111000000032170ee410000000190b064e100000001abb449a1000000014df2136100000000858bf58100000001eb3765d10000000190cd0dc100000000859879e100000000859c1a01000000000000000,0x700000003266749353a6460002000008006000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,7,2,5,11],⟨[0,1],[]⟩⟩,[(8415,.height 7),(7078,.vote 3 4),(33162,.vote 4 5),(25634,.vote 5 6),(14672,.vote 6 7),(1819,.nested 4 5),(3812,.both 5 6),(5408,.both 6 7)],0x100000009cc1b190100000008c652fe8100000008beb5f741000000082f1df42100000007df64b9a100000007158adc4100000006fb857bc10000000617c6df0100000003ebdcc28100000003ceb14781000000057918f78100000004b45a25410000000402feba4100000003e9008741000000032c45d241000000023ba0a1810000000207b6928100000004bb2d10010000000419fb4101000000037e03cf6100000002db520de1000000020db7f5c10000000196193e210000000252ba4741000000019623a4a1000000010d77110100000000c2ce6e0100000003a8e9ed41000000030c8d2701000000018645fd8100000001a0953d41000000014541bf41000000008219b6810000000186400381000000008212908100000000821ae281000000000000000,0xe00012667526a74c8b000200000018000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,2,5,13],⟨[0,1],[]⟩⟩,[(8271,.height 7),(6779,.vote 3 4),(33121,.vote 4 5),(26414,.vote 5 6),(15180,.vote 6 7),(1686,.nested 4 5),(3535,.both 5 6),(5014,.both 6 7)],0x100000009abadfe8100000008ab8d39d100000008ab87b05100000008188fa55100000007d2c283d100000006f51a72e1000000070728e16100000006117f0d210000000400a9d18100000003d832c5e10000000570ba6e7100000004acef23f100000003fb1e088100000003db60fe5100000003341b12c100000002550b7f0100000002177e13a1000000040d13eaf100000003f5e96cb10000000350c9925100000002c7ba48610000000218bb9c11000000019a271ca1000000024f931561000000019a0ee57100000001221820e100000000cf7455c100000003619d5f8100000002d3adb6210000000169d5c4a1000000012d783c61000000007895682100000001bb9273110000000169ed7dc10000000078aaf4610000000078979501000000000000000,0x3800019599b499269801801010000080c000000000100000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,2,5,15],⟨[0,1],[]⟩⟩,[(8169,.height 7),(6720,.vote 3 4),(33224,.vote 4 5),(26652,.vote 5 6),(15180,.vote 6 7),(1657,.nested 4 5),(3473,.both 5 6),(4926,.both 6 7)],0x1000000098f821fc10000000892a2e731000000088f2700510000000801d7493100000007b6c0162100000006e0ef57e100000006ddf2db210000000600155ee100000003f749cdc100000003ce4c6ea100000005611d4a51000000049f80789100000003ef8d160100000003d18760e1000000032befceb10000000250bd11c100000002130811e1000000048b3b537100000003e7d163d10000000360ee53f100000002be4c5de10000000213cb3df1000000019600a47100000002490094210000000196005bd10000000120b5236100000000ce4882c100000002c6f353e1000000016372e66100000001283a87d10000000076770c6100000001638e2ec1000000007684cda10000000076849381000000000000000,0xe00065666a4c934c02300082000041800000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,7,2,5,23],⟨[0,1],[]⟩⟩,[(7110,.height 7),(472,.vote 3 4),(39511,.vote 4 5),(30083,.vote 5 6),(15714,.vote 6 7),(1840,.both 3 4),(1840,.both 5 6),(3429,.both 6 7)],0x1000000080ef4d4c1000000074389a2c100000007545cd09100000006b0a6c251000000066bbc993100000005d53986b100000005e3a564d10000000549875ac10000000548f15ac100000003f6570ea100000003aca64cd10000000319be31d100000002a5dcca310000000216f4692100000001c3c55431000000034d42407100000002332ed26100000003a165221100000003319403c1000000025dbe0e1100000001fc2aa91100000002a4a5b03100000001a697aea100000001c3b6381100000000e19b361100000001a697aea100000000e10cc421000000023544ac51000000015330c241000000011aa256210000000071154a21000000011a8f73010000000071062e010000000071062e01000000000000000,0x7b21806accda52cca3108680c000400c100000002000000800000000004000000000200000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,2,5,31],⟨[0,1],[]⟩⟩,[(6690,.height 7),(4972,.vote 3 4),(38720,.vote 4 5),(29912,.vote 5 6),(14417,.vote 6 7),(1847,.both 5 6),(3441,.both 6 7)],0x1000000081eb60231000000075b6cb081000000076c4ef11100000006e71ef30100000006c19c7c810000000602798fd10000000610f25971000000054a4eeea100000003e645553100000003ad7eea4100000003d2857ed10000000347f64dd100000002c2c6731100000002c8e5d15100000002497550d100000002497550d10000000202361c4100000003ea4936b100000003651938a100000002c7a61d910000000239bc31410000000208a9a8d100000001884b454100000001d80253d1000000011e198dd1000000011e198dd100000000c8618fa100000001545a3b61000000007172fd010000000071744161000000000000000,0x78075673695995a64246c06203003180000200001840000000200000000080000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,2,5,34],⟨[0,1],[]⟩⟩,[(7714,.height 6),(22790,.height 7),(25123,.vote 4 5),(2909,.vote 4 6),(9693,.both 3 4),(19386,.nested 4 5),(9693,.successor 5),(2691,.slope 6 7)],0x10000001e76f630210000001982a3c63100000012f5fbce7100000014b8200d6100000010a292d7110000001281476e910000000e4f2a86110000000ea246aba10000000cadaa11f100000007406260010000001a86eb67c100000015f363d7e1000000119087aae10000000f06c58a410000000b7ab1f2a100000009b6da533100000005100b1c010000000d558272310000000e25776a9100000008aeab6f11000000093950202100000007c0bd10b1000000037d2776010000000c17580de1000000072b32d4a100000005d08cc3e100000002536fa40100000013ff7fce210000001034e536310000000c94194f610000000a5d40b09100000007a7f7bfa100000005d07a7461000000025360fe01000000072b287e910000000368b906210000000253675f21000000000000000,0x7001a0000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,5,35],⟨[0,1],[]⟩⟩,[(7618,.height 6),(22790,.height 7),(25401,.vote 4 5),(2785,.vote 4 6),(9663,.both 3 4),(19325,.nested 4 5),(9663,.successor 5),(2755,.slope 6 7)],0x10000001e598099a1000000196928951100000012dcb16f6100000014a27f16e1000000108b20f8f1000000126d63c3610000000e399c0df10000000e9181abd10000000ca00b5ea100000007371601010000001ac7ac334100000015d75b81b100000011780a48610000000ef044df010000000b671086d100000009a9d8a0110000000506bebd010000000d4a9595510000000e1a00f7d100000008a7885ef10000000931ca83e100000007ba797091000000037a4b0a010000000c0d80ab6100000007254d08d100000005cbd083f100000002517d98010000001022fef0110000000c851b90e10000000a50003d61000000079ce444d100000005cbe2d37100000002518c3e0100000007256390d10000000365f33be100000002518f9e61000000000000000,0x7001a0000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,5,39],⟨[0,1],[]⟩⟩,[(4170,.height 6),(25807,.height 7),(25866,.vote 4 5),(9525,.both 3 4),(19051,.nested 4 5),(9525,.successor 5),(6056,.slope 6 7)],0x10000001d284768610000001849e24a3100000011aca34bf100000013a8ef3e710000000f63911551000000117befdfd10000000d1a6e29510000000dae0df0a10000000b1766b03100000005c22bb20100000018eeb2c68100000014104655510000000f5aecb6210000000d2df0aef10000000960076cc1000000080b4c8ea10000000379176c010000000d1a60cb710000000de6b4e67100000008882851510000000910650ea1000000079e4f4431000000036da5bc010000000be1d54a21000000070b8176c100000005b6c698a1000000024922ec010000000be1d54a21000000070b8176c100000005b6c698a1000000024922ec01000000070b70c1710000000359ab0ca10000000249158e21000000000000000,0x70014000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,7,2,5,43],⟨[0,1],[]⟩⟩,[(837,.height 6),(26863,.height 7),(40775,.vote 4 5),(3933,.both 3 4),(11663,.nested 4 5),(5831,.successor 5),(10098,.slope 6 7)],0x100000017c56ad56100000013baf01db100000011730786710000000fb3336c710000001041b4f9f10000000f1118ef510000000d1c9ab6d10000000b77245ea100000007c1cc6b610000000422263b0100000012b741e6e10000000eacbfdc310000000af001a7c100000009c2ded2010000000693ea02810000000513cbb02100000001b0878a010000000c17e257710000000b90e8927100000008fa4fdcd1000000088db3d9a10000000611363b6100000003aa6a6001000000093f6b77c1000000061c2e2781000000049c0fd5210000000271a60401000000087d6958b1000000061c4077010000000271b4aa010000000271b21ba1000000000000000,0x369c0002921800000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,5,47],⟨[0,1],[]⟩⟩,[(868,.height 6),(26578,.height 7),(41880,.vote 4 5),(3602,.both 3 4),(11374,.nested 4 5),(5687,.successor 5),(10012,.slope 6 7)],0x100000017895b61c1000000138ba2b0e1000000115229c7610000000f8c4c306100000010405042e10000000f043876210000000d1c19f7210000000b6d8d9b4100000007a50590910000000421eba30100000012bf2f79410000000ec176c8610000000ad0b148810000000a272dad31000000069082d25100000004ff2d704100000001b363f6010000000bf8e0ab610000000b6a4a946100000008fa185b210000000882d37f4100000005f192f49100000003a5c08701000000091d3eac81000000061457b6510000000483025441000000026e805a0100000006146a05d1000000026e8f0001000000026e929e41000000000000000,0x369c0002921800000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,5,55],⟨[0,1],[]⟩⟩,[(1744,.height 6),(22525,.height 7),(39627,.vote 4 5),(2322,.successor 1),(8342,.wait 3 4 3),(12040,.nested 4 5),(6020,.successor 5),(7381,.slope 6 7)],0x1000000146c2cc981000000110c4d83c10000000ec42585a10000000ded44fa210000000cba0c0f010000000b9f60c7010000000aa468bb010000000917c9160100000008cadb08c1000000040899b40100000011af4282210000000e0cf466610000000a8aa9b4c1000000085275f30100000005886f6c010000000612b6d42100000001fe7e09010000000aafe8c48100000009e4954d21000000069bb90e0100000006142ae80100000006cc4e59c1000000030f1e8401000000088c1d05c1000000048ef43c0100000005193ba421000000020a14580100000005194df3a1000000020a22fe01000000020a1b5e81000000000000000,0xf000050000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,5,63],⟨[0,1],[]⟩⟩,[(20101,.height 7),(10535,.vote 3 4),(58397,.vote 4 5),(916,.vote 5 6),(10050,.slope 6 7)],0x10000000fc7906b010000000d88784c010000000d398174010000000be0147f810000000c5b0fa7010000000a1bf788010000000a1bf7880100000007dcdf6901000000059dc74a01000000035eaf2b010000000b49602d01000000090a480e010000000761e44181000000059dc74a01000000035eaf2b01000000035eaf2b01000000011f970c0100000008fc7dc80100000007dcee0f0100000006bd5e5601000000059dce9d01000000047e3ee401000000035eaf2b01000000059dce9d01000000035eaf2b01000000035eaf2b01000000023f1f7201000000023f10cc01000000000000000,0x3da700000282000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,5,69],⟨[0,1],[]⟩⟩,[(1069,.height 3),(30598,.height 7),(4935,.successor 2),(12605,.gap 3 6),(10939,.nested 4 5),(22928,.both 5 6),(16924,.successor 6)],0x100000018a669960100000015dc9eb8c10000001acb9e073100000016cbeb08c100000011d14745410000000fbfc252810000001279fa28610000000f6e6d56a100000010cf6c77010000000a3023e80100000011b3ca23c10000000fbfbf46810000000f6e6987a100000009a2e578010000000915b7cdc10000000a301f56010000000495a9260100000019099ae9e1000000156506106100000010d842a1d10000000dc0f161c10000000dc0f6e00100000007a418a5010000000dc0eccfc100000007a410422100000007a414d601000000030e6ebc0100000010d842a1d10000000dc0f161c100000009b59903e100000007a414112100000007a418a501000000030e71c80100000007a4104221000000030e6b1281000000030e6ebc01000000000000000,0x2000,4⟩,
  ⟨⟨[0,0,1,1,7,2,5,71],⟨[0,1],[]⟩⟩,[(1084,.height 3),(30598,.height 7),(4929,.successor 2),(12594,.gap 3 6),(10942,.nested 4 5),(22933,.both 5 6),(16921,.successor 6)],0x100000018a8b56bf100000015de3db3e10000001ace22df7100000016cdf7231100000011d2954f510000000fc0f3ece1000000127bca60310000000f6fdc82b100000010d07259f10000000a30aec60100000011b5a44f410000000fc108cac10000000f6ff6981100000009a3bd75c10000000916b8f0510000000a30ce12d10000000495f073210000001a1f0741c100000015665653f1000000115aa871210000000dc1b9b7b10000000dc1c4b43100000007a47aed210000000dc1d9048100000007a48bdac100000007a4950281000000030e9aae010000000dc1cfb0b100000007a48414e100000007a48d3ca1000000030e94762100000007a49e2a41000000030ea20101000000030ea95401000000000000000,0x2000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,7,2,5,77],⟨[0,1],[]⟩⟩,[(31864,.height 7),(9773,.vote 4 5),(16,.vote 4 6),(14347,.nested 4 5),(30071,.both 5 6),(13930,.successor 6)],0x10000001e557394410000001b5efe27d10000001e67feed5100000019b06fcb910000001c5fad6a31000000195de87a810000001c66e9400100000017af5a1e410000001008adc1710000000d5c9b0a0100000012a3a67761000000106f436f210000001008a6e4910000000dc417a9410000000d5d7b1eb1000000080453d8b100000006033e2b610000001c670b97e100000017af76bcd100000017bb1dab8100000013ad458b510000000d5ca865110000000a057eb2310000000d5c9e19c10000000a05761e210000000603499e0100000004023114010000000e5f5fd1e10000000ba8e380d1000000040234476100000004022d6a81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,2,5,79],⟨[0,1],[]⟩⟩,[(31875,.height 7),(9757,.vote 4 5),(14352,.nested 4 5),(30081,.both 5 6),(13935,.successor 6)],0x10000001e568ddf710000001b605a2f210000001e69e7daf100000019b1ecb0f10000001c5fa5d591000000195f15dec10000001c68a38a9100000017b0a86091000000100a21a9410000000d5dc6bf0100000012a5621cd10000001070c9fad1000000100a2257a10000000dc46f67c10000000d5dc7c49100000008051116010000000603ccc5a10000001c68a595b100000017b0aa148100000018661c722100000013ae20f0f10000000d5dc78a710000000a065592010000000d5dc890010000000a06566c010000000603cd7401000000040288f8010000000ba90f2c8100000004028849a1000000040288f801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,2,5,87],⟨[0,1],[]⟩⟩,[(16020,.height 7),(12794,.vote 5 6),(4028,.wait 3 4 3),(29475,.nested 4 5),(27726,.both 5 6),(9957,.successor 6)],0x10000000ec6d9d1a10000000bfa330a810000000c8e4cdc010000000a6f1aaec100000009d1e08b410000000962e2228100000009f6fbf4010000000855d7034100000001fc3605c100000000df0cd3410000000e743501e10000000bafd1e9210000000a2cfd3bc10000000929085de1000000082440ed0100000001ca9fef8100000000bdfe19c10000000ed2a0dc810000000c0e3ba0a10000000bcdca14c1000000098772156100000003161c57a1000000017bfc33810000000bd461dc01000000095e1fad8100000002ecc9efc1000000015aed7a01000000011d2932810000000010875cc100000000fc1a7901000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,2,5,95],⟨[0,1],[]⟩⟩,[(16723,.height 7),(12710,.vote 5 6),(4851,.wait 3 4 3),(29217,.nested 4 5),(27480,.both 5 6),(9019,.successor 6)],0x10000000f5776a1010000000c7b452d610000000cdd6395e10000000ac0dcc70100000009c55c5a210000000963eedc4100000009c60d44c1000000084154f081000000025cc23841000000010cd757010000000f069dda010000000c32838ae10000000a80324901000000092b5b82c10000000810d8bb81000000022c46034100000000ec896b0100000010da0388e10000000df6f1c6710000000c2af306c100000009d1e0bc0100000003ed4e03c100000001d93022010000000dc17a800100000009a96d058100000003c4da4d4100000001b8d3900100000000102e4901000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,2,5,103],⟨[0,1],[]⟩⟩,[(40410,.height 7),(2052,.successor 1),(21231,.gap 3 6),(17127,.nested 4 5),(8563,.successor 5),(10616,.successor 6)],0x100000024fc7e53810000001f43922f410000001fc0c1ea010000001bf3075121000000163a17836100000014b9ead1c10000001525384d41000000129025128100000012fb63e801000000097db1f40100000023af3dd3810000001dbb9510410000001a2684b12100000012455305010000000fe0d0a6c10000000fd18f0301000000071e541d010000001d61297b01000000199376352100000012004fc8810000000f6b43e0c10000000fd16cd501000000071e36d101000000156a1208c10000000be9d524210000000bdd1e710100000004bed8fa010000000be9d5242100000004c904bc8100000004bed8fa01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,5,111],⟨[0,1],[]⟩⟩,[(42337,.height 7),(21375,.vote 4 5),(24192,.nested 4 5),(12096,.successor 5)],0x10000002bef82cb01000000252d22b801000000211eed78010000001e6ac2a501000000237c8c880100000021cbef05010000001dbdb9c5010000001b098ef20100000010e6027f010000000d84cecc01000000288e4f180100000021cbef05010000001b098ef2010000001d4a4d6e010000001687ed5b010000000d84cecc010000000a239b19010000001dbdb9c5010000001b098ef2010000001a5c86120100000017a85b3f010000000d84cecc010000000a239b19010000001687ed5b0100000010e5f02f810000000a239b190100000006c267660100000006c258c001000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,1,7,2,5,119],⟨[0,1],[]⟩⟩,[(34896,.height 7),(15830,.vote 4 5),(3089,.successor 1),(3050,.successor 2),(20518,.gap 3 6),(8238,.nested 4 5),(4119,.successor 5),(10259,.successor 6)],0x10000001d97b3e20100000019b030a3810000001aed7b720100000016f22c73c1000000130a96e5c100000010841eae8100000011721235810000000eb01973010000001258329001000000092c1948010000001ba738e24100000017675520c10000001575a179f10000000d8a8225c10000000b5e1c67410000000f497f780100000006e112f60100000019e26a4e0100000015814d4cc1000000102cd47d810000000d1398dd010000000f497f780100000006e112f60100000011f8ee2281000000092e4d3f010000000b771f9a0100000004960ca40100000004960ca401000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,7,2,5,127],⟨[0,1],[]⟩⟩,[(16798,.height 7),(15040,.vote 5 6),(4636,.wait 3 4 3),(28645,.nested 4 5),(26683,.both 5 6),(8199,.successor 6)],0x10000000f194123110000000c401b12e10000000c7b7c7d610000000a70c291a100000009c0d1e291000000095b0334a10000000996649f21000000081cbec3e10000000247536f61000000011577c2a10000000f09b0b9b10000000c3084ce710000000a61267221000000094b613a11000000080d16ee410000000237ab99c10000000105c436e100000012415063c10000000f487123f10000000e2d6001910000000bc594d2410000000542b7599100000002e20328e10000000df83e502100000009d9a25481000000040437000100000001ec09ea01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,21],⟨[0],[1]⟩⟩,[(9781,.vote 1 2),(10436,.vote 6 7),(15481,.wait 1 2 1),(11113,.both 3 4),(11820,.nested 6 7),(14775,.late 1 6),(26594,.late 1 8)],0x10000001e0a5d55e1000000174f3c93e100000016fdd71a910000002000caea31000000172c466951000000181c21cfb10000001105c76df10000001873448851000000113158ca4100000022786b3c810000001806a21b110000001954a3ee61000000108304b30100000010247a05110000000a3f58bda10000000fe0370ba100000009e82eb2010000000f6c6de9610000000841825981000000034d60040100000016e99b2e810000000e1e820f110000000f6c83e261000000084194a901000000079ec701a1000000034d6eaa0100000008bd11b6c1000000034d6eaa01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,23],⟨[0],[1]⟩⟩,[(17226,.vote 1 2),(8934,.vote 3 4),(11883,.vote 6 7),(14541,.both 1 2),(10883,.both 3 4),(12178,.late 1 6),(12178,.late 1 7),(12178,.late 1 8)],0x10000001a057075a100000013b390c63100000013a5612a710000001bfe1b1741000000141614b54100000014861392b10000000e5001127100000014fddc39510000000e8be565c10000001d74c5c60100000014492dddb1000000154f5357510000000d9c275c010000000e6f90f6a100000008a25d08e10000000d7fd2ece1000000082a7e04010000000d041aff2100000006ce13ae0100000002b8d4ac010000000c1eafd9b100000006ce13ae0100000006b1bf3ee100000002b8d4ac0100000002b8d4ac01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,29],⟨[0],[1]⟩⟩,[(51774,.vote 1 2),(4297,.vote 6 7),(6496,.nested 6 7),(13019,.late 1 6),(4899,.late 1 7),(19515,.late 1 8)],0x100000021c23c1c010000001b53df94a100000019644d260100000018e91eb981000000150e1880810000001df55d8b4100000015976e954100000014ba273e810000001168771a4100000014ba273e810000001168771a4100000010b9a64b810000000dd0b249810000000d454eb1810000000a8ad137810000000a8ad1378100000007feca458100000009b32d5c01000000074662050100000002e8f4020100000009b32d5c01000000074662050100000002e8f40201000000045d6e030100000002e8f40201000000000000000,0x4,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,31],⟨[0],[1]⟩⟩,[(33420,.vote 1 2),(15968,.vote 5 6),(34055,.vote 6 7),(73,.late 1 6),(73,.late 1 7),(16411,.late 1 8)],0x100000013eb023c510000001112ce617100000010379c0e5100000010969677010000000e3e8621c10000001265015f010000000eb19b31010000000ebefa0b010000000cd7e81a010000000ebefa0b010000000cd7e81a010000000ce75d9f010000000b0daa88010000000b097d32010000000931e0c6010000000931e0c601000000075a445a01000000058b029a0100000003b3662e0100000003ab0b8201000000000c88020100000000042d560100000000042d5601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,29,39],⟨[0],[1]⟩⟩,[(37356,.vote 1 2),(17316,.vote 6 7),(8517,.wait 1 2 1),(18406,.late 1 7),(18406,.late 1 8)],0x100000020d027f6f10000001978e79b8100000018853a37010000001ddf00cbd100000016a09946010000001d215d5ec100000014b94088010000001910a7b32100000012836622010000001910a7b321000000128366220100000014166c78f10000000e6632fe010000001491ffb4010000001074cc90010000001074cc90010000000c57996c010000000a4f7594c1000000062bccb601000000041d332401000000083a664801000000062bccb601000000062bccb601000000041d332401000000000000000,0x100000,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,47],⟨[0],[1]⟩⟩,[(42462,.vote 1 2),(10977,.vote 6 7),(8749,.wait 1 2 1),(18906,.late 1 7),(18906,.late 1 8)],0x100000021b44e3e710000001a29fc2081000000192fb4cb010000001eaecdcf51000000173df47a010000001debe958c10000001549554c0100000019bf0604210000001304251e0100000019bf0604210000001304251e0100000014a22aea710000000eca55c20100000014cd431701000000108a246e0100000010a16aae810000000c679b52810000000a97333ac10000000656b70a010000000439cf5c010000000656b70a010000000439cf5c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,55],⟨[0],[1]⟩⟩,[(43735,.vote 1 2),(7537,.vote 6 7),(9156,.wait 1 2 1),(19786,.late 1 7),(19786,.late 1 8)],0x10000002345ef32c10000001b61c596810000001a5bd64a01000000201c638ac10000001852e6ea010000001f507659010000001646fdd2010000001af1c9ba8100000013e6bcee010000001af1c9ba8100000013e6bcee0100000015649685a10000000f7a92f20100000014f9aa470100000010be06e681000000106d268e010000000c51dcea810000000b15619f0100000006a23efa01000000046c29fc0100000006a23efa01000000046c29fc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,63],⟨[0],[1]⟩⟩,[(45778,.vote 1 2),(3011,.vote 6 7),(9622,.both 1 2),(20794,.late 1 7),(20794,.late 1 8)],0x100000025599518110000001ce1e829010000001be2d93661000000212e994d21000000199021da01000000211f08954100000017826a1dc10000001bd116da7100000014daae26010000001bd116da7100000014daae26010000001605a18e710000000fd4494101000000156b82138100000010c5aa778100000010c5aa77810000000c1fd2db810000000b9aba1bc100000006f8c36a0100000004a5d79c0100000004a5d79c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,93],⟨[0],[1]⟩⟩,[(14658,.vote 1 2),(12195,.wait 1 2 1),(16994,.wait 5 6 5),(10286,.late 1 6),(45867,.late 1 8)],0x10000002e1731fad100000023da793961000000224ff88fc10000002805082b010000001ef0d47a810000002add21cfd10000001f15e864c100000024caf800010000001bb6c44f8100000024caf800010000001bb6c44f810000002190e7d501000000180b7246410000001208849d010000000ece7472010000000ece7472010000000b946447010000001e45db582100000014e1e543e10000000a4087e2010000000c4e530d0100000006742f8781000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,5,7,29,95],⟨[0],[1]⟩⟩,[(46197,.vote 1 2),(28848,.vote 5 6),(160,.wait 5 6 5),(24796,.late 1 8)],0x10000001ba44fb4010000001761bea9810000001619790c010000001619790c0100000013547ba40100000018e37840010000001358a198010000001358a198010000001093a430010000001358a198010000001093a430010000001097ca24010000000dd2ccbc010000000dc8c924010000000b07f1b0010000000b07f1b00100000008471a3c0100000008686f2001000000059eddd801000000058ad6a801000000000a039801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,29,127],⟨[0],[1]⟩⟩,[(11806,.height 0),(44245,.vote 1 2),(43949,.late 1 8)],0x10000002c3484cf01000000274b1e48210000002261bca1010000002261bca1010000001d78588a01000000274b20b8010000001d78588a010000001d78588a01000000188ef473010000001d78588a01000000188ef47301000000188ef4730100000013a5905c01000000188ef4730100000013a5905c0100000013a5905c010000000ebc2c450100000013a5905c010000000ebc2c450100000009d2c82e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,1],⟨[0],[]⟩⟩,[(25443,.height 7),(7925,.vote 1 2),(32133,.vote 6 7),(9918,.both 1 2),(9189,.wait 5 6 5),(15392,.nested 6 7)],0x100000018f29638e1000000134c57f40100000012131e3561000000178790c52100000011214dee110000001639781c010000000f5a001881000000145f58f3210000000e3a703e21000000145f58f3210000000e3a703e2100000010ca322bd10000000b3b9be9710000000b3b9d3a0100000008fc7dc80100000008fc7dc80100000006bd5e5601000000059dcd4c71000000023f1f72010000000d9cd56da100000008fc7cdc210000000d6b83442100000008fc7cbac10000000c1d6a9b01000000077d1209810000000c4bf38b21000000077d11e8210000000c4bf38b21000000077d11e8210000000a0cd3d5d1000000059dcd4c71000000047e3ee401000000035eaf2b01000000035eaf2b01000000023f1f7201000000023f1e64c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,7,31,2],⟨[0],[1]⟩⟩,[(2636,.vote 1 2),(42030,.vote 6 7),(2608,.both 1 2),(7564,.wait 5 6 5),(16224,.nested 6 7),(26718,.late 1 8),(2221,.slope 5 6)],0x100000017eee30d1100000015ed691a610000001467c004a100000014bd239dd100000011935a304100000014c66be8d100000011431e4e010000001181d933410000000e713a8c810000001181d933410000000e713a8c810000000e2fdf42410000000b1b9b50c10000000bba78d0010000000961f8c9010000000961f8c901000000070978c20100000005dd36f8c1000000025878b4010000000b5f49f0610000000b05dd34a1000000095db3ba41000000090d77d8010000000767d070810000000767d07081000000053e6d8ec100000004b10eb4010000000384cb07010000000384cb07010000000258875a010000000258801301000000000000000,0x600000000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,3],⟨[0],[1]⟩⟩,[(36108,.vote 6 7),(8913,.wait 5 6 5),(19659,.nested 6 7),(32364,.late 1 8),(2955,.slope 5 6)],0x10000001be7aaf4c10000001a894072e10000001969665fa10000001802dd3521000000153d982c41000000181ef4f6710000001581f82a41000000143b35d6b1000000116f55c7e1000000143b35d6b1000000116f55c7e10000001058f772310000000d5f8e78510000000e3303f7010000000b5c0212c10000000b5c0212c10000000885002e81000000071965683100000002d6fc66010000000e0328aaa10000000b4d24c7410000000b9184c54100000008ea6095e100000008ea6095e1000000064617795100000005ae0ec50100000004428b13c100000004428b13c100000002d707628100000002d6ee53c1000000000000000,0x80000000,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,5],⟨[0],[1]⟩⟩,[(24108,.vote 6 7),(17109,.wait 1 2 1),(13063,.nested 6 7),(16328,.late 1 6),(29391,.late 1 8)],0x100000026db07a6f10000001cc999b6e10000001c55d2c28100000026dac5c4810000001bd41b35b1000000229cc9aec10000001808e59a0100000021da02bda1000000171d48d44100000021da02bda1000000171d48d4410000001be7cf7aa1000000123f882ba1000000123f9069010000000e993f3ac10000000e993f3ac10000000af2ee0c81000000091fbd380100000003a64bb001000000166e712c810000000e994fb581000000149b45d6410000000c2a65c441000000149b45d6410000000c2a65c44100000010f4ec6aa1000000091fcaf3a1000000074cad590100000005798202c100000005798202c100000003a656ac8100000003a64bb001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,7],⟨[0],[1]⟩⟩,[(16406,.vote 1 2),(26613,.vote 6 7),(12846,.wait 1 2 1),(9808,.nested 6 7),(12260,.late 1 6),(22067,.late 1 8)],0x10000001d2c6f56a1000000159d39b76100000015464cee010000001c9fe8298100000014e4e94a0100000019fcdba981000000120bb40b0100000018c2445f91000000115ace660100000018c2445f91000000115ace660100000014676c9a810000000db37899010000000db37146010000000af5f2c1010000000af5f2c1010000000838743c0100000006d9bc4c8100000002bd7732010000000af6176001000000092268d001000000092268d00100000006d9ce9c01000000057b0bb001000000041c48c401000000041c48c40100000002bd85d80100000002bd85d801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,9],⟨[0],[1]⟩⟩,[(16348,.vote 1 2),(20917,.vote 6 7),(14143,.both 1 2),(10798,.nested 6 7),(13498,.late 1 6),(24296,.late 1 8)],0x1000000204556efe1000000179dc35f31000000175bc97b210000001e654db42100000016232508310000001dd41e286100000014b45009610000001be817a2c1000000131b926e810000001b0fd6cbc100000012675c660100000017010d33210000000f15c5e4410000000e54ab13c10000000c116773810000000b76effe81000000090d0e8101000000078ae7860100000003045c9c0100000010a4b435210000000a250be76100000010f84ad3610000000a0e7c9a810000000df3f75f21000000078ade5e4100000004867fed81000000030455490100000003045c9c01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,5,7,31,11],⟨[0],[1]⟩⟩,[(22758,.vote 1 2),(16291,.vote 6 7),(9352,.both 1 2),(8674,.wait 5 6 5),(15502,.nested 6 7),(1216,.late 1 6),(26206,.late 1 8)],0x1000000188a1e892100000012662a3961000000121a5b3b21000000166891a28100000010ff5629d100000016ad375981000000109f5c75810000001455ea31010000000f27011fc100000013fd362f010000000e24496f4100000010bf39f9610000000bf66048a10000000ae12f33c10000000991e8838100000008b4267e81000000072d6f4d0100000005fb31406100000002647ce001000000083fa7658100000007f98a7fc100000005fb2818a10000000396b053810000000264758d010000000264775381000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,13],⟨[0],[1]⟩⟩,[(17187,.vote 1 2),(19023,.vote 6 7),(14381,.both 1 2),(10980,.nested 6 7),(13725,.late 1 6),(24705,.late 1 8)],0x100000020baf17b8100000017ee153d7100000017aaff21410000001ee84261a1000000168282f1210000001d8062cc6100000014707072210000001c60509cc1000000136de36e010000001b846aaac100000012b6a3cf010000001764265c210000000f56c106010000000e926a92810000000c456738010000000ba855420100000009340d6a0100000007ab608301000000031159ce01000000114172c0210000000a39d604010000000e3018f22100000007ab608301000000049a06b501000000031159ce01000000031159ce01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,15],⟨[0],[1]⟩⟩,[(43359,.vote 1 2),(15764,.vote 6 7),(407,.wait 5 6 5),(9273,.nested 6 7),(10739,.late 1 6),(20458,.late 1 8)],0x10000001cf9abca01000000179d941d210000001600907c0100000016305bf0c100000012513642110000001a077ea341000000130e635541000000131e15c0410000000fd540aa2100000012e90641410000000f3a7e22610000000fb913b9d10000000c7ff10eb10000000bda27782100000009fffa9d41000000097b53dfc1000000077ffd5581000000063ff7db51000000028002c6010000000855385821000000063fea1fb100000003bff3ae41000000027ff7c981000000027ff6b641000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,21],⟨[0],[1]⟩⟩,[(16113,.vote 1 2),(11371,.vote 6 7),(14243,.wait 1 2 1),(9339,.both 3 4),(10874,.nested 6 7),(13593,.late 1 6),(24467,.late 1 8)],0x10000001c244e8bb100000015e91d91c1000000159c6072310000001dacc4371100000015832c1c8100000016da27ab91000000102247ae5100000016f3fc3771000000102f31f4410000001f5162136100000015db44b5b1000000173b1277010000000f30f3e6410000000ed0ae81f1000000099c7d40610000000e64ce8b61000000091d5d4f0100000007987e87010000000309cc360100000014af1756610000000cbde013b10000000e1dadd5010000000798755f4100000006cc5004610000000309c4e3010000000309cc3601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,23],⟨[0],[1]⟩⟩,[(22930,.vote 1 2),(1538,.vote 3 4),(11532,.vote 6 7),(11818,.both 1 2),(10095,.both 3 4),(9353,.nested 6 7),(11691,.late 1 6),(21044,.late 1 8)],0x1000000178ec275b1000000124b06ac410000001219d88f3100000018cc547511000000120dabd7a10000001283aee7110000000d10ce56910000001283b9b0f10000000d10d3bb810000001acf8dcbe100000013603f4f31000000134c6ea4610000000d10d6fde10000000cdff5b5e100000007d6e639210000000cdff9e2a100000007d6e84f810000000688693501000000029cf6e2010000000b895aa93100000006886dc8e1000000065790ada1000000029cfa8b81000000029cf6e201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,29],⟨[0],[1]⟩⟩,[(49195,.vote 1 2),(9664,.vote 6 7),(9143,.nested 6 7),(11428,.late 1 6),(20571,.late 1 8)],0x10000001d77f1aac100000017f8940d210000001650f250c100000016a62764810000001295524c510000001a4f72e7010000001328738d010000001376ec0d410000000f94f3e0010000001376ec0d410000000f94f3e001000000109a8675e10000000cc5a173a10000000c0179b14100000009b4ef304100000009b4ef304100000007a9ca04810000000662c9dc01000000028dea580100000008f0c76de10000000662d797a1000000028df55481000000028dea5801000000000000000,0x4,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,31],⟨[0],[1]⟩⟩,[(43852,.vote 1 2),(12751,.vote 6 7),(5671,.both 5 6),(12071,.nested 6 7),(3748,.late 1 6),(21907,.late 1 8)],0x1000000181a9fab7100000013b246e8d1000000125ea20171000000127d0efda10000000f6b5eacd10000001595247ca10000000fd926d2a1000000100701a5c10000000d0714dc51000000100701a5c10000000d0714dc510000000d6dcb0d710000000afdfc9f1100000009d7259ff10000000806a19bf10000000806a19bf10000000698611fe1000000057f09c1310000000232d20801000000057eef8b110000000232bd0fe10000000232cf5f61000000000000000,0x8,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,39],⟨[0],[1]⟩⟩,[(41779,.vote 1 2),(14979,.vote 6 7),(8125,.wait 1 2 1),(17559,.late 1 7),(17559,.late 1 8)],0x10000001f4d9b0071000000184cd5b5c100000017645e76010000001c7d8f2f2100000015960987010000001bca32bdc100000013c51ef9010000001811b1a57100000011a94d9d010000001811b1a57100000011a94d9d0100000013a5d41bc10000000dbc91b301000000139fab92010000000fb2efa8010000000fb2efa8010000000bc633be0100000005e319df0100000003ecbbea0100000007d977d40100000005e319df0100000005e319df0100000003ecbbea01000000000000000,0x4000000,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,47],⟨[0],[1]⟩⟩,[(40961,.vote 1 2),(14435,.vote 6 7),(8381,.wait 1 2 1),(18112,.late 1 7),(18112,.late 1 8)],0x10000002049fa2b710000001910bdee010000001820f545010000001d63459e21000000164412c0010000001caa3ee2c1000000146482320100000018d3c20e710000001237b2400100000018d3c20e710000001237b2400100000014443e7ec10000000e2b51c001000000143de28001000000103182000100000010318200010000000c25218001000000061290c001000000040c608001000000061290c001000000040c608001000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,55],⟨[0],[1]⟩⟩,[(44970,.vote 1 2),(8873,.vote 6 7),(8673,.wait 1 2 1),(18742,.late 1 7),(18742,.late 1 8)],0x1000000216977643100000019efe4b78100000018f7c863010000001e6900cea1000000170a5796010000001da9789fc1000000151a11b00100000019b0df173100000012d9ea920100000019b0df173100000012d9ea920100000014f8bd5fc10000000ea97d8e0100000014379e7f010000001026473e810000000ff2784e010000000bf5da3a810000000648a3860100000004306d04010000000648a3860100000004306d0401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,31,63],⟨[0],[1]⟩⟩,[(46525,.vote 1 2),(6040,.vote 6 7),(8913,.both 1 2),(19261,.late 1 7),(19261,.late 1 8)],0x100000022a71c54910000001ac0c54f0100000019d486fa910000001f3109cc7100000017adad8d010000001ebc5ff3e100000015d5284ca10000001a5a0acb81000000135f8dff010000001a5a0acb81000000135f8dff0100000015782a25a10000000f068ccc010000001462c36b010000001014a3dd010000001014a3dd010000000bc6844f0100000006752f5501000000044e1f8e01000000044e1f8e01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,5,7,31,95],⟨[0],[1]⟩⟩,[(49965,.vote 1 2),(27476,.vote 5 6),(124,.wait 5 6 5),(22436,.late 1 8)],0x10000001905221881000000152a5cf301000000140155c081000000140155c081000000117fc4c5010000001686c820810000001182fbc8810000001182fbc8810000000f016acd010000001182fbc8810000000f016acd010000000f04a1d0810000000c8310d5010000000c7b4e0c0100000009fcf4140100000009fcf41401000000077e9a1c01000000051351ea010000000503cc58010000000007c2c901000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,31,127],⟨[0],[1]⟩⟩,[(10802,.height 0),(48987,.vote 1 2),(40211,.late 1 8)],0x1000000287203710100000023f3910fe10000001f751f1f010000001f751f1f010000001af6acf60100000023f39148010000001af6acf6010000001af6acf60100000016783acd010000001af6acf60100000016783acd0100000016783acd0100000011f9c8a40100000016783acd0100000011f9c8a40100000011f9c8a4010000000d7b567b010000000d7b567b0100000008fce45201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,39],⟨[0],[1]⟩⟩,[(9633,.vote 4 5),(9892,.both 1 2),(5148,.successor 2),(15711,.gap 3 5),(14635,.both 4 5),(9543,.successor 5),(35439,.late 1 7)],0x100000018cbcfb0f100000013f2b020e100000013e09d17c100000014c545e7010000001303b3e98100000010fbcdeea10000000cdaa0fb410000000e08e8a8d10000000c475985a10000000f2f7f9cf10000000d39350e31000000082974da710000000667eb6be100000013379d83d10000000b9ff0ed510000000b9ff6ec8100000005c9c7f00100000008c77401d10000000382f8cde10000000382fd9a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,47],⟨[0],[1]⟩⟩,[(1706,.vote 1 2),(14920,.vote 4 5),(5197,.successor 0),(8595,.wait 1 2 1),(23194,.both 4 5),(7697,.successor 5),(38691,.late 1 7)],0x10000001ca01402a10000001a10d9bcf1000000174877821100000019f3ae1021000000174873fa510000001ac6f85c6100000015524a0a8100000016f1327be10000001428e694c10000000ed24642a10000000c270425d10000000bcfcaae61000000090776c041000000150c7a45610000000f9dc2fbd10000000a643c820100000006ed7dac010000000590b7ea41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,7,55],⟨[0],[1]⟩⟩,[(37650,.vote 1 2),(9106,.vote 3 4),(17748,.gap 3 5),(35496,.late 1 7)],0x100000017cd4ad00100000016a98f170100000014d3a17601000000147f006c0100000012d7db3a0100000010dc14fe010000000ce48886010000000c8fe77c010000000ae8c24a0100000011d9f81c010000000fde31e00100000009eadf2c0100000007ef18f00100000016880d18010000000be6a568010000000ee04ec20100000007ef18f00100000003f78c7801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,7,63],⟨[0],[1]⟩⟩,[(7424,.height 0),(48856,.vote 1 2),(16084,.vote 4 5),(27636,.late 1 7)],0x10000001b67a0fa010000001850f59681000000153a48c201000000145433640100000012239ca6010000001850f4de0100000012239ca601000000113d8748010000000f0cf08a010000000f715c8c010000000c5ab070010000000c5ab0700100000009440454010000000c5ab0700100000009440454010000000944045401000000062d583801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,9],⟨[0],[1]⟩⟩,[(5820,.vote 1 2),(63315,.vote 2 3),(2703,.vote 3 4),(3964,.both 1 2),(2938,.nested 2 3),(17005,.late 1 6),(4255,.slope 4 5)],0x10000000a7fbb3a81000000071581936100000006c323b081000000065c5f3f41000000039e3a4201000000053a08892100000002d98b4d0100000004c05154e1000000025fd3070100000005e2a2b241000000039e3a420100000004c05154e100000002d98f9401000000035428c381000000016d3383810000000260b53c6100000000f3791a0100000000f37e4981000000000000000,0xea98006c68000,7⟩,
  ⟨⟨[0,0,1,1,5,11],⟨[0],[1]⟩⟩,[(16417,.vote 1 2),(65252,.vote 2 3),(14862,.late 1 6),(3469,.slope 4 5)],0x10000000a76b0a10100000007e9093fc10000000724478d01000000057b13030100000003d1de790100000004351e3001000000028be9a60100000003d1de79010000000228a9ef010000000517d34c0100000003d1de790100000003d1de7901000000028be9a6010000000129bf250100000000c67f6e01000000000000000,0x354c003660c0200,7⟩,
  ⟨⟨[0,0,1,1,5,13,1],⟨[0],[]⟩⟩,[(25967,.height 6),(13277,.vote 1 2),(25231,.vote 5 6),(10258,.both 1 2),(9504,.both 4 5),(15765,.nested 5 6)],0x10000001668e625c1000000109e5ba4610000000f634041c10000001559a9b3710000000e8be2fec100000013ae5ea4e10000000ca8b8c0e1000000119bc48c210000000b98d60ee10000000ed15c14a100000009330f38410000000bd2baf67100000006ff4651810000000a88801be100000005b3725c0100000005ed5743910000000247c35c010000000c25f707c10000000768147fc10000000cd8b2941100000007b498eac10000000a8f5134e100000005d16eace10000000ac47a782100000005e56da8e100000007fa1200a1000000037fa6d241000000061f529071000000026fbf998100000005ed6139910000000247cb540100000002761c0d41000000000000000,0x4000400,4⟩,
  ⟨⟨[0,0,1,1,5,13,2],⟨[0],[1]⟩⟩,[(17698,.vote 1 2),(37126,.vote 2 3),(25169,.vote 5 6),(334,.both 1 2),(179,.successor 3),(4873,.both 5 6),(5052,.late 1 5),(9568,.late 1 7)],0x10000000cd9572b110000000a442569010000000987b9bb9100000007b7ab95510000000727083da10000000a6e269b910000000731055011000000063631c6f100000005a5913e5100000005151c0d8100000004847b84e100000003f3fe037100000003636049e100000003c3bd8aa100000002d2c71b4100000001b1bd1611000000012124faa1000000052eff0131000000050325d11100000003c3994dc100000003cd96603100000002d2b4cbc100000001b19f125100000001211654a1000000012113e801000000000000000,0x2040000000010000000000000,6⟩,
  ⟨⟨[0,0,1,1,5,13,3],⟨[0],[1]⟩⟩,[(21187,.vote 1 2),(39737,.vote 2 3),(19588,.vote 5 6),(6496,.late 1 5),(6496,.late 1 6),(6496,.late 1 7)],0x100000010b298e0010000000d597c14010000000c577c200100000009ebfa600100000009322040010000000dcb306001000000097013a00100000007fc5f600100000007428540010000000688ab200100000005ced100010000000514f6e001000000045b1cc00100000004d703800100000003a142a001000000022d8e60010000000173b440010000000688ab200100000004d70380010000000514f6e00100000003a142a001000000022d8e60010000000173b440010000000173b44001000000000000000,0x80000000800,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,5,13,5],⟨[0],[1]⟩⟩,[(7437,.vote 1 2),(23413,.vote 5 6),(822,.successor 0),(10984,.both 1 2),(364,.successor 3),(9900,.both 4 5),(17062,.nested 5 6),(1165,.late 1 5),(28854,.late 1 7)],0x10000001760a60b410000001101aeaae100000010897a3281000000182911a12100000010b15dcfc100000014916a9c810000000d9427208100000013c48090810000000d2db4368100000010b140ad010000000a8aebf3410000000d2d9beee100000007e82eac810000000bdc581dc10000000696e7d6e10000000696cf8f4100000002a2be60010000000e7efe0ce100000008c922afc10000000bdc4570810000000696d8468100000008c9058d0100000003f41003410000000696bffee100000002a2b1ec810000000696db762100000002a2c7e58100000002a2b47901000000000000000,0x808008008,6⟩,
  ⟨⟨[0,0,1,1,5,13,7],⟨[0],[1]⟩⟩,[(17279,.vote 1 2),(38031,.vote 2 3),(16919,.vote 5 6),(354,.both 1 2),(496,.successor 3),(4548,.both 4 5),(8935,.both 5 6),(13438,.late 1 7)],0x10000000c5b06551100000009d3941bb1000000093abcba91000000077d1ad7710000000718fbba2100000009aad355c100000006c34cfb41000000060889b641000000059c7ff5e100000004f13997c100000004852fd76100000003d9c9d0110000000365d56ca100000003adda902100000002ce42855100000001ab0788f100000001273ddf6100000003a3421c0100000002ba65477100000001a31528f1000000011759ade100000001175dbe81000000000000000,0x200,6⟩,
  ⟨⟨[0,0,1,1,5,13,9],⟨[0],[1]⟩⟩,[(33434,.vote 2 3),(4746,.vote 5 6),(1876,.both 1 2),(11313,.gap 1 3),(651,.successor 3),(10662,.nested 5 6),(13328,.late 1 5),(23990,.late 1 7)],0x1000000179adeeac10000001116338bc100000010b80ff64100000014161297e10000000e20e23dc10000001a53cde5c100000011d73fcda100000015744985210000000e080753810000000e20d1ec41000000082b9d7dc10000000e07eed9410000000818f9c3410000000d67c235c1000000077295f0010000000772818a2100000002faa2600100000011106b0dc10000000a09b6d7410000000d67b7394100000007728cc841000000077278626100000002fa9b0d010000000772818a2100000002faa2600100000002fa920e81000000000000000,0x4008000,6⟩,
  ⟨⟨[0,0,1,1,5,13,11],⟨[0],[1]⟩⟩,[(4950,.vote 1 2),(47662,.vote 2 3),(5913,.vote 5 6),(1919,.both 1 2),(9889,.gap 1 3),(9889,.late 1 5),(9889,.late 1 6),(9889,.late 1 7)],0x10000001371ea86a10000000cf31be4910000000cc0371be10000000fef2653710000000af018f3810000001557bbc3510000000dc722048100000010bf502d810000000af018f3810000000b65f969e100000006846427810000000b2508c57100000006846427810000000a7bdcaa710000000586a1ff0100000005fc8275610000000235da66010000000756c027610000000586a1ff010000000235da66010000000235da6601000000000000000,0x40010000,6⟩,
  ⟨⟨[0,0,1,1,5,13,13],⟨[0],[1]⟩⟩,[(4241,.vote 1 2),(34004,.vote 2 3),(11491,.vote 5 6),(2576,.both 1 2),(7620,.gap 1 3),(2244,.both 4 5),(9865,.nested 5 6),(7842,.late 1 5),(20116,.late 1 7)],0x1000000136c1ef3010000000d769362010000000d2d91b7410000001013bfc7a10000000b74faaa81000000154c05faf10000000dbc3c5d61000000113ae0c7c10000000b74ea22a10000000b7cab720100000006dfcab8010000000b7e871c0100000006dfc4be010000000a5b135dc100000005ba699fa100000005c4069901000000024a9122010000000a5b2d61c100000005ba7f4da100000005c41c4701000000024aa27a0100000005c40563a1000000024a902a81000000025240f201000000000000000,0x10,7⟩,
  ⟨⟨[0,0,1,1,5,13,15],⟨[0],[1]⟩⟩,[(22819,.vote 1 2),(43902,.vote 2 3),(6107,.vote 5 6),(2580,.nested 2 3),(8198,.late 1 5),(8198,.late 1 6),(8198,.late 1 7)],0x1000000147ef1c601000000100de6be410000000edac1dc010000000bd93cca010000000aeeb0d80100000012d97562010000000ca1a480010000000a14036601000000092977740100000007ab4a8a0100000006c0be98010000000669d39e01000000057f47ac01000000061ba4f8010000000494bbba0100000002bfa3d60100000001d517e4010000000494bbba0100000001d517e40100000001d517e401000000000000000,0x2000,6⟩,
  ⟨⟨[0,0,1,1,5,13,21],⟨[0],[1]⟩⟩,[(6137,.vote 1 2),(62043,.vote 2 3),(15088,.vote 5 6),(519,.successor 0),(4412,.both 1 2),(4737,.late 1 6),(7064,.late 1 7)],0x10000000a99874581000000083020df6100000007eedb2681000000090e2b054100000006533229010000000831aa238100000005694b7a81000000076232a9610000000501910e01000000084410bd41000000058917e1010000000698186161000000043776c601000000047b8fba41000000025e4ed801000000034c059de100000001943490010000000387730d41000000019694790100000002a594f961000000010f0da601000000010f032181000000000000000,0x400000000030000,8⟩,
  ⟨⟨[0,0,1,1,5,13,23],⟨[0],[1]⟩⟩,[(16257,.vote 1 2),(57152,.vote 2 3),(12934,.vote 5 6),(6828,.late 1 6),(6828,.late 1 7)],0x10000000cf8f604010000000aa059530100000009eb8ef40100000007a181a80100000006de27e40100000009eb8ef40100000006de27e401000000061ace20010000000557745c0100000006de27e401000000061ace20010000000557745c0100000004941a9801000000030d671001000000024a0d4c01000000024a0d4c010000000186b38801000000024a0d4c010000000186b38801000000000000000,0x200,6⟩,
  ⟨⟨[0,0,1,1,5,13,29],⟨[0],[1]⟩⟩,[(840,.height 0),(54846,.vote 2 3),(3971,.successor 0),(9559,.both 1 2),(10262,.nested 2 3),(10262,.late 1 6),(10262,.late 1 7)],0x10000000da5cb7e310000000a526b2bb1000000092cca54610000000bed65b961000000075707400100000010b5924f810000000ad3beb2610000000c9d8ce3b100000007a55238010000000a525c236100000005bbfdaa010000000a52591c1100000005bbfdaa0100000007a54922110000000370cb660100000005bbf617b1000000024b32440100000005bbf617b1000000024b324401000000024b2c3561000000000000000,0x1000,7⟩,
  ⟨⟨[0,0,1,1,5,13,31],⟨[0],[1]⟩⟩,[(27081,.vote 1 2),(50155,.vote 2 3),(11382,.late 1 6),(11382,.late 1 7)],0x1000000155ec78801000000117595578100000010483680010000000cb86a94010000000b31a57801000000101ccb44010000000b063a3c010000000a2d221001000000087af1b8010000000b31a5780100000008e77dce01000000087af1b801000000065c354a01000000051691080100000003d0ecc60100000003d0ecc601000000028b488401000000028b488401000000000000000,0x8,6⟩,
  ⟨⟨[0,0,1,1,5,13,45],⟨[0],[1]⟩⟩,[(10488,.height 0),(5748,.height 4),(493,.successor 0),(22908,.wait 1 2 1),(17653,.wait 4 5 4),(42710,.late 1 7)],0x10000002393ad5f610000001b2d11b521000000186024f0610000002393aae631000000186023d9c100000020b89885c10000001568da68c100000020c6c7f331000000154ca3a421000000186022aa010000000d2c9a3b01000000154ca1dc810000000a5fb748010000001f1f1d88a100000012ef101bf100000012ef0ea041000000098be2c4010000000e0067d2310000000599c3b8c10000000599c28901000000000000000,0x2,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,5,13,47],⟨[0],[1]⟩⟩,[(16558,.vote 1 2),(10339,.wait 1 2 1),(23629,.wait 4 5 4),(49474,.late 1 7)],0x100000027fe5eeca10000001e1f224fa10000001cb7f41961000000213d86b10100000019bf814bc10000002505d1440100000019bf6670c10000001e5a18420100000016c6f3a32100000015c12c74e10000000e31c1b30100000012aca3f6110000000b4e5344010000001fe34d2641000000150b436871000000131d7b6b410000000b0eeccc0100000005c6e2bac1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,13,61],⟨[0],[1]⟩⟩,[(16473,.height 0),(20605,.both 1 2),(7237,.gap 1 3),(55685,.late 1 7)],0x10000002b14035401000000213c47d3510000001df45febc10000002e9eb049210000001d3aae680100000029972d48610000001ad96f2221000000290b257d3100000018e4a47c010000002739476771000000174689be0100000020a94658b100000012ab7b5d0100000020a94658b100000012ab7b5d0100000017c2a3c6e10000000c72523e01000000068fca6121000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,13,63],⟨[0],[1]⟩⟩,[(11831,.height 0),(44128,.vote 1 2),(44041,.late 1 7)],0x100000027602f580100000022742b2ca10000001d882382010000001d88238201000000189c1d97010000002274296d01000000189c1d9701000000189c1d970100000013b017ac01000000189c1d970100000013b017ac0100000013b017ac010000000ec411c10100000013b017ac010000000ec411c1010000000ec411c10100000009d80bd601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,15,1],⟨[0],[]⟩⟩,[(21476,.height 6),(22644,.vote 1 2),(2937,.vote 4 5),(23823,.vote 5 6),(8372,.both 1 2),(7756,.wait 4 5 4),(12992,.nested 5 6)],0x100000012e67941b10000000e21b64a710000000d1955b0b10000001197d74c710000000c568e5e8100000010b924cfc10000000aec013ec10000000eae86a3c100000009f94ca4c10000000bfe1ddda10000000795d56001000000099817e48100000005b060080100000004bd9c704100000001e57558010000000a5de935b100000006763afcb10000000a91fcefe100000006a313910100000009234f6fc1000000053ba136c100000008fe269bc1000000053ba748c1000000064dbdd5a100000002d830040100000004da72888100000001e575580100000001e56e3501000000000000000,0x80001000,4⟩,
  ⟨⟨[0,0,1,1,5,15,2],⟨[0],[1]⟩⟩,[(24207,.vote 1 2),(21942,.vote 2 3),(24478,.vote 5 6),(201,.successor 3),(5471,.both 4 5),(8914,.nested 5 6),(14787,.late 1 7)],0x10000000e6b0332610000000c0f29c7c10000000b11646a610000000943e18a71000000085050bb510000000b9cef5451000000085a51385100000007a0b5e5d10000000690428d3100000005eb145d7100000005402ef9b100000004a9aa42b100000003f0253b61000000034825da7100000001500e46010000000626e98cc100000005d12b5261000000046025e951000000046a26665100000003481ede3100000001f80b4ab1000000015008af610000000150100261000000000000000,0x40000040000000,6⟩,
  ⟨⟨[0,0,1,1,5,15,3],⟨[0],[1]⟩⟩,[(28021,.vote 1 2),(16066,.vote 2 3),(19644,.vote 5 6),(248,.successor 3),(6755,.both 4 5),(11007,.nested 5 6),(18259,.late 1 7)],0x100000011cdae3f610000000e469b77010000000daab39d610000000b70cfa9e10000000a440be9d10000000e570295310000000a50699331000000096b3c5f91000000081acb7dd1000000074ee22c51000000067bd7fd3100000005c20186b100000004dce6f561000000040d5ee111000000019ef67801000000072ed9bd6100000005672881d10000000573862b31000000040d6351d1000000026e6fd131000000019efa0561000000019eef08e1000000000000000,0x20100000,5⟩,
  ⟨⟨[0,0,1,1,5,15,5],⟨[0],[1]⟩⟩,[(23566,.vote 1 2),(23775,.vote 5 6),(663,.both 1 2),(356,.successor 3),(9684,.both 4 5),(15780,.nested 5 6),(26176,.late 1 7)],0x1000000169d96c56100000012256e859100000010e970284100000011e5c0f7a10000000eb78c56c1000000138f56f1610000000dc454a2a10000000eb787bbb10000000b9e5bd0c10000000bc7262cf1000000094b88f141000000094b84fea100000006f8a2ce8100000005cf24c0a10000000252dd2801000000099d0e18d100000007bef4dec100000007bef043b100000005cf32ecc100000004ce8eb4f1000000037c600d41000000037c5c1aa10000000252e87e810000000252d9d881000000000000000,0x808000,5⟩,
  ⟨⟨[0,0,1,1,5,15,7],⟨[0],[1]⟩⟩,[(20233,.vote 1 2),(31879,.vote 2 3),(3470,.vote 4 5),(15993,.vote 5 6),(195,.successor 3),(5294,.both 4 5),(8627,.nested 5 6),(14310,.late 1 7)],0x10000000d78a799c10000000af28aac810000000a3aac03c1000000090e800681000000086eef2ce10000000b566f5481000000082ec4a28100000007c110d56100000006eee7a28100000005ba4099c10000000514dc35210000000483224ca100000003cf99cb41000000032cf7abf100000001452f120100000004725fe76100000003c1f1f58100000001e7e6882100000001453ba741000000014530aac1000000000000000,0x100,6⟩,
  ⟨⟨[0,0,1,1,5,15,9],⟨[0],[1]⟩⟩,[(4592,.vote 1 2),(31517,.vote 2 3),(5922,.vote 5 6),(12407,.gap 1 3),(2934,.successor 3),(9473,.nested 5 6),(11841,.late 1 5),(21314,.late 1 7)],0x1000000169d012b210000000f38c01b010000000f38b957210000001206c142210000000c932d31210000001834e94d410000000fce79721100000012cba0bbc10000000c234398410000000cb3903521000000074814e5210000000c60517a4100000006f42577e1000000069dde5f0100000002a58c26010000001073a15e41000000094370eda10000000c0ec63bc1000000069de2f2e100000006be46e14100000002a58fcf8100000002a58c2601000000000000000,0x8000,6⟩,
  ⟨⟨[0,0,1,1,5,15,11],⟨[0],[1]⟩⟩,[(10640,.vote 1 2),(39927,.vote 2 3),(7169,.vote 5 6),(2254,.both 1 2),(7275,.gap 1 3),(7275,.nested 5 6),(9093,.late 1 5),(16368,.late 1 7)],0x1000000117e359c810000000bf611b0c10000000bba5c29010000000e653213b10000000a298cb4410000001341d48ec10000000cbe9103a10000000eed1f3be10000000a2994f1a10000000a3a93e0b10000000618f0384100000009e3f35b010000000618f5b6810000000514c39b0100000002084e3e0100000006a5a649a10000000514d156a10000000208593a8100000002084e3e01000000000000000,0x4000,6⟩,
  ⟨⟨[0,0,1,1,5,15,13],⟨[0],[1]⟩⟩,[(9367,.vote 1 2),(38132,.vote 2 3),(8980,.vote 5 6),(6208,.gap 1 3),(3643,.both 4 5),(9851,.nested 5 6),(5028,.late 1 5),(18790,.late 1 7)],0x100000011407ba9210000000c775171610000000bed9b2d210000000d39169b0100000009fd70d21100000012c8674bc10000000c5112d0b10000000e33f11d5100000009fd6a90d1000000093647dd5100000005fe7790310000000951d600b100000005fe73fa6100000004feb7925100000001ff7e6201000000083575f75100000004feae9bd100000004531a0bb100000001ff77366100000001ff7adfe1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,15,15],⟨[0],[1]⟩⟩,[(22462,.vote 1 2),(39478,.vote 2 3),(5178,.vote 5 6),(5978,.nested 2 3),(5978,.nested 5 6),(7473,.late 1 5),(13452,.late 1 7)],0x100000010b44caa810000000c9bb627210000000bb1720581000000098593c681000000085a3a7981000000128a8f04c10000000c31a403c10000000a3089a501000000085a265541000000062e4d94810000000502f44781000000065904a3810000000502e94b01000000042d17be8100000001abaa6c01000000042cfc474100000001ab94730100000001ab9bc601000000000000000,0x8004000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,5,15,21],⟨[0],[1]⟩⟩,[(15087,.vote 1 2),(52990,.vote 2 3),(21076,.vote 5 6),(3323,.late 1 6),(7525,.late 1 7)],0x10000000b026c1d0100000009254f79010000000895b1dd01000000075f54bd010000000628f79d010000000895b1dd010000000628f79d010000000628f79d0100000004f29a7d01000000068809fe010000000551acde010000000551acde01000000041b4fbe010000000285e03d0100000001ae957e01000000017c498401000000011d372301000000011d37230100000000be24c201000000000000000,0x808000080000002000,7⟩,
  ⟨⟨[0,0,1,1,5,15,23],⟨[0],[1]⟩⟩,[(15673,.vote 1 2),(51063,.vote 2 3),(23698,.vote 5 6),(717,.late 1 6),(8850,.late 1 7)],0x10000000a73999d0100000008ced41b6100000008502c0301000000073e753601000000062cbe690100000008502c0301000000062cbe6901000000062cbe6901000000051b079c01000000064141e001000000052f8b1301000000052f8b1301000000041dd4460100000002f79a020100000001fa66ac01000000003d8a6501000000002906ee01000000000000000,0x3802000003ffff81fc00bff00fffffe0780ffc03fffff0006000,28⟩,
  ⟨⟨[0,0,1,1,5,15,29],⟨[0],[1]⟩⟩,[(25818,.vote 1 2),(46534,.vote 2 3),(7222,.vote 5 6),(10213,.late 1 6),(10213,.late 1 7)],0x10000001367562f010000000fe4f82f410000000ed68d33010000000c8e28b5010000000a45c437010000000ed68d33010000000a45c437010000000a45c4370100000007fd5fb9010000000b69f67601000000092191f801000000092191f80100000006d92d7a01000000036c96bd010000000248647e01000000036c96bd010000000248647e01000000000000000,0x8,6⟩,
  ⟨⟨[0,0,1,1,5,15,31],⟨[0],[1]⟩⟩,[(25852,.vote 1 2),(47757,.vote 2 3),(7914,.vote 5 6),(9239,.late 1 6),(9239,.late 1 7)],0x1000000118d9bc5010000000e60ead7c10000000d6c49f1010000000b5ba10701000000094af81d010000000d6c49f101000000094af81d01000000094af81d01000000073a4f33010000000a534c92010000000842a3a8010000000842a3a8010000000631fabe010000000318fd5f010000000210a8ea010000000210a8ea01000000000000000,0x20,6⟩,
  ⟨⟨[0,0,1,1,5,15,47],⟨[0],[1]⟩⟩,[(19701,.vote 1 2),(21168,.vote 4 5),(7326,.both 1 2),(16745,.wait 4 5 4),(35060,.late 1 7)],0x10000001c8c9c40210000001567fdbac10000001478d6cea100000017839a39a1000000123f168cc10000001a809d2f21000000126cd7bda100000015779b28a10000001033177bc10000000e4d91f4f10000000a0f104f010000000bd1125fc10000000803113e010000000ee9b9e8b100000007d62638010000000418081bc1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,15,63],⟨[0],[1]⟩⟩,[(44366,.vote 1 2),(11484,.vote 2 3),(5957,.successor 0),(4766,.nested 2 3),(2383,.successor 3),(31045,.late 1 7)],0x10000001bce2afa01000000189a1d4ea10000001566162301000000138d619041000000105f094601000000197c3bdb8100000011bf4a4681000000105f0946010000000d365f738100000010484f67010000000d1448a5010000000d1448a50100000009e041e3010000000a689d1d0100000006f068be01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,21],⟨[0],[1]⟩⟩,[(9067,.vote 1 2),(34307,.vote 2 3),(38592,.vote 3 4),(2826,.both 1 2),(2826,.both 3 4),(12381,.late 1 6)],0x10000000b8fae890100000008eec09d2100000008a7944e410000000888c41f41000000066d1133c10000000640f876e10000000406755c610000000542d36de10000000390d99d4100000005d19a5f21000000041fa08e81000000041fa08e8100000002c4724e0100000001b1f9d0a100000000ad97204100000000ad972041000000000000000,0x1002024080,6⟩,
  ⟨⟨[0,0,1,1,5,23],⟨[0],[1]⟩⟩,[(15018,.vote 1 2),(27288,.vote 2 3),(44954,.vote 3 4),(6,.both 3 4),(12734,.late 1 6)],0x10000000cceafd2c10000000a9e967ee100000009f6042901000000088996bdb1000000071d587f410000000889171ce100000005b0c9cce100000005b0e49e310000000444a65fc10000000445e3ae6100000002d961e7810000000444f7ce0100000002d8a5340100000000005e59c1000000000000000,0x50068000,6⟩,
  ⟨⟨[0,0,1,1,5,29,1],⟨[0],[]⟩⟩,[(33842,.height 6),(5892,.vote 1 2),(20696,.vote 5 6),(14695,.both 1 2),(6808,.successor 2),(18066,.nested 5 6)],0x10000001edf6d703100000016ecb96241000000162bd271710000001c5013ca8100000012c58bba010000001cdb2dd021000000126437f1610000001758a1ae910000000edd7d5281000000191f1d569100000010630be281000000138852aff10000000c1999d70100000008d0b593310000000386b5c00100000010e1ae433100000009d45651710000000f3eb2906100000008316a7a010000000edd6ea32100000007d016b1610000000cc4806e91000000060cb6f2810000000e8afc169100000007924582810000000ab78c4ff1000000050c2e57010000000386a84f61000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,5,29,2],⟨[0],[1]⟩⟩,[(6206,.height 0),(30113,.vote 1 2),(40579,.vote 5 6),(11551,.late 1 6),(11551,.late 1 7)],0x100000014a7a0d0010000001212ad30c10000000f7db89c010000000e333e8f010000000ce8c482010000001212acb6010000000ce8c482010000000b9e4a75010000000a53d068010000000b9e4a75010000000a53d068010000000909565b0100000007bedc4e0100000003df6e27010000000294f41a0100000007bedcc8c100000006746241010000000529e834010000000529e8340100000003df6e270100000003df6e27010000000294f41a01000000000000000,0x802001f80000000000000,9⟩,
  ⟨⟨[0,0,1,1,5,29,3],⟨[0],[1]⟩⟩,[(35117,.vote 1 2),(32364,.vote 5 6),(16260,.late 1 6),(16260,.late 1 7)],0x10000001d133cc001000000177cf50d0100000015ce6d900100000013fd39c401000000122c05f8010000001970d52801000000122c05f801000000105ad22c010000000e899e6001000000105ad22c010000000e899e60010000000cb86a94010000000ae736c80100000005739b640100000003a2679801000000091602fc010000000744cf30010000000744cf300100000005739b640100000005739b640100000003a2679801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,5],⟨[0],[1]⟩⟩,[(3687,.vote 1 2),(26172,.wait 1 2 1),(33805,.nested 5 6),(36336,.late 1 7)],0x100000017ca626e810000000e1302ef810000000f1ebfdd81000000239c088151000000149651a9010000001584cbb6810000000cd92925810000001c9c66c2410000000f94f20b410000001c9c66c2410000000f94f20b41000000153805d8210000000a93926d810000000787b23d010000000090d3320100000021a125525100000012e3d813010000001ae9ed2c410000000e2ae20e410000001ae9ed2c410000000e2ae20e4100000013cdf5db210000000971ec098100000006660bd901000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,7],⟨[0],[1]⟩⟩,[(23164,.vote 1 2),(28403,.vote 5 6),(9100,.wait 1 2 1),(19666,.late 1 6),(19666,.late 1 7)],0x100000020dc8cea410000001904a7828100000018004b74010000001db7d5334100000015fa7cdc010000001ced38090100000013f1c81401000000189542c181000000119530b001000000189542c181000000119530b0010000001343cd23410000000d2fe4840100000008d17ea70100000004654c2c0100000008ca9858010000000697f242010000000697f2420100000004654c2c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,9],⟨[0],[1]⟩⟩,[(31408,.vote 1 2),(14538,.vote 5 6),(181,.both 1 2),(21508,.nested 2 3),(10664,.nested 5 6),(21701,.late 1 7)],0x1000000115402ce610000000bc4f962310000000b4512aa21000000055a31b7a10000000546c657010000001e0924aaa10000001354e682210000000ac9e45e710000000aa2fa85010000000551e49521000000053bbb3101000000080b30026100000007e9d54801000000028dc74a4100000002778ace0100000014eceac2610000000bee4618210000000493eb1d5100000004781f82010000000310fc284100000002fabfac01000000000b1e3e21000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,5,29,11],⟨[0],[1]⟩⟩,[(22970,.vote 1 2),(28127,.vote 5 6),(8477,.gap 1 3),(3789,.nested 2 3),(18319,.late 1 6),(18319,.late 1 7)],0x10000001e175ab7410000001688204fc100000015b0b587c1000000176e386f01000000110bc6770100000020aca1370100000015881e4b8100000016a1fdb8010000001060e2e801000000136f25b2010000000da3052c0100000011b9273b010000000c48aa2e01000000080963e501000000041838ba01000000093f741d810000000624551701000000041838ba01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,29,13],⟨[0],[1]⟩⟩,[(23746,.vote 5 6),(7259,.successor 0),(20578,.both 1 2),(26325,.late 1 6),(22091,.late 1 7)],0x10000002346028fa10000001bdde75a810000001965e5cb2100000027e5c758f10000001a94d4220100000021d15ddfc10000001651e419410000002101d0b3e1000000152ba2c2010000002101d0b3e1000000152ba2c20100000019df168d910000000fc27162010000000c581b1d9100000004f00ea2010000001231a4cde100000008d37e2d010000000d86f1f89100000005e2541e0100000004f0070f41000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,29,15],⟨[0],[1]⟩⟩,[(23910,.vote 1 2),(26826,.vote 5 6),(9256,.both 1 2),(20004,.late 1 6),(20004,.late 1 7)],0x100000021c10b33c1000000198cb8bb01000000189756f6810000001e27bac6c1000000165b30b8010000001daf9e2b0100000014707c590100000018f142158100000011e28d600100000018f142158100000011e28d6001000000138b17eb410000000d69ea080100000008ed8485010000000478a3580100000006b4f504010000000478a35801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,21],⟨[0],[1]⟩⟩,[(9084,.vote 1 2),(11185,.vote 5 6),(7590,.successor 0),(21517,.both 1 2),(27526,.late 1 6),(23098,.late 1 7)],0x10000002476a8d4110000001cb80dd1410000001a233ef9d1000000296f84b1410000001b3e26530100000022e6a543e100000016e0edc5a1000000223f7f5b7100000015ad48748100000021e68b23f100000015861ed2010000001a97a938310000001004eb34810000000ce83b2b610000000529ad9c0100000013062705b1000000093a9356010000000e24f2456100000006270ce4010000000529b4ed21000000000000000,0x6,7⟩,
  ⟨⟨[0,0,1,1,5,29,23],⟨[0],[1]⟩⟩,[(31699,.vote 1 2),(15750,.vote 5 6),(9874,.both 1 2),(21339,.late 1 6),(21339,.late 1 7)],0x10000002401b3c1b10000001b413377410000001a3b73b221000000200d95485100000017d9230a010000001faac735c100000015cdab4f410000001a6a626dc100000013141c08010000001a77bb300100000013141c0801000000146c4fb0210000000e4f150601000000098610204100000004c507020100000007278a830100000004c5070201000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,29,29],⟨[0],[1]⟩⟩,[(35051,.vote 1 2),(37389,.vote 5 6),(70,.both 1 2),(75,.late 1 6),(27415,.late 1 7)],0x10000001b9e43369100000016e2a20dc10000001578d86b61000000127be10901000000126aae0201000000188c8c43410000001266f7fbc10000000f673be2210000000f582f3c010000000f673be2210000000f582f3c010000000c5296bb410000000c45b0760100000006294c6d810000000620b2ea01000000000abd3cb100000000044aa20100000000044cc1c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,31],⟨[0],[1]⟩⟩,[(41003,.vote 1 2),(32029,.vote 5 6),(6618,.late 1 6),(20349,.late 1 7)],0x100000019a51a810100000015030d9261000000139e0a170100000012e0b26901000000109a81e20100000016a1924c01000000109a81e2010000000fdd2a34010000000d96f9ad010000000fdd2a34010000000d96f9ad010000000cd9a1ff010000000a9371780100000006d2919501000000048c610e01000000017aaf5c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,61],⟨[0],[1]⟩⟩,[(60143,.vote 1 2),(119,.both 1 2),(39738,.late 1 7)],0x10000002380abf1210000001ca88d6a810000001a9e1e9cf1000000164e2686d100000016349106010000001f1115d621000000162e41fb6100000011d995142100000011c3a7380100000011d995142100000011c3a738010000000d6503a1710000000d52bd6a0100000008f0722ec100000008e1d39c0100000000074f4961000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,29,63],⟨[0],[1]⟩⟩,[(12043,.height 0),(43124,.vote 1 2),(44832,.late 1 7)],0x100000028153b000100000023128e36010000001e0fec40010000001e0fec4001000000190d44e001000000231293a001000000190d44e001000000190d44e001000000140a9d8001000000190d44e001000000140a9d8001000000140a9d80010000000f07f620010000000f07f620010000000a054ec001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,1],⟨[0],[]⟩⟩,[(25048,.height 6),(26383,.vote 1 2),(24715,.both 1 2),(23854,.nested 5 6)],0x10000001291a8ab8100000009fe377f510000000ad34756c10000001a7dc5f7510000000e214e460100000010c16d20a100000009030bcbe1000000158afd82510000000aaa0f4381000000158afd82510000000aaa0f43810000001098350d610000000732d041010000000044523c01000000113c0d7f8100000009c1fe66c1000000198ea625510000000d545792010000000fb02430a100000008361517e100000014be06ce5100000009ff41ad8100000014be06ce5100000009ff41ad810000000fed67776100000006aa2bc901000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,5,31,2],⟨[0],[1]⟩⟩,[(49532,.vote 1 2),(10442,.vote 5 6),(19286,.nested 5 6),(20740,.late 1 7)],0x100000012f994a641000000103851d1810000000e9bccea810000000cfdf7c1010000000bc07ae60100000010633b7e010000000bc07ae6010000000a679e98c100000008e528e1810000000a679e98c100000008e528e18100000007d14570810000000609d6dd01000000005332d4010000000eeb8681810000000d789b04810000000ac6e26a010000000ac6e26a01000000081529cf81000000081529cf810000000563713501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,3],⟨[0],[1]⟩⟩,[(13131,.vote 1 2),(39860,.vote 5 6),(14464,.nested 5 6),(32545,.late 1 7)],0x10000001dcf522a010000001986e19ca1000000183f79c50100000017091ca5010000001434e6b20100000019f87947010000001434e6b201000000133243c201000000102a539f01000000133243c201000000102a539f010000000f5b6adf010000000c1fc08c01000000040a9a66010000000a1a5d600100000008151780010000000815178001000000060fd1a001000000060fd1a001000000040a8bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,5],⟨[0],[1]⟩⟩,[(29282,.vote 5 6),(7673,.wait 1 2 1),(19398,.nested 5 6),(43646,.late 1 7)],0x1000000257d4ebc910000001ea7268cc10000001d40d9ff0100000023552c14210000001b1959ea0100000020113482a1000000184ccedb010000001d71a557b100000015ade243810000001d71a557b100000015ade24381000000178e1e9b4100000010426a9d01000000056b7b5001000000105cfc7c210000000ad6e7fa010000000d2f3367b100000008212dfb810000000d2f3367b100000008212dfb810000000a016a5341000000056b73fd01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,7],⟨[0],[1]⟩⟩,[(16544,.vote 1 2),(27915,.vote 5 6),(6027,.wait 1 2 1),(15235,.nested 5 6),(34279,.late 1 7)],0x10000001e661b39910000001812fa6e6100000016f9987a010000001a791e9c61000000154880e5010000001adf818dc10000001315b28681000000160f99d0710000001106cde1c1000000160f99d0710000001106cde1c100000011a61504810000000cc51ade810000000441b4d8010000000883625d01000000066289c5c1000000066289c5c10000000441b12e81000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,5,31,9],⟨[0],[1]⟩⟩,[(17996,.vote 1 2),(26580,.vote 5 6),(9412,.gap 1 3),(3463,.nested 5 6),(17378,.late 1 6),(25171,.late 1 7)],0x1000000232d32cf810000001ad08c45a100000019aa8671810000001cd25d15810000001563718fe100000022968051c1000000184290c9010000001ae3c3a701000000136875a8c10000001804a46de1000000111c5cae41000000158304c0c10000000e8e5a888100000004da24480100000010a8c5018100000009b423f1010000000c5556cf0100000007471af4c10000000961aa0cc100000004da11f881000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,11],⟨[0],[1]⟩⟩,[(26241,.vote 1 2),(26947,.vote 5 6),(7181,.gap 1 3),(5580,.nested 5 6),(10749,.late 1 6),(23303,.late 1 7)],0x10000001c813d430100000015da21228100000014e4c4ab01000000173282ca0100000011694d56010000001d06139c0100000013ceb49601000000156c8d69010000000fd88f01010000001356f8bb010000000dedd601010000001123a2dd010000000be2696c0100000003f61e420100000007ec59d00100000005f1435c0100000003f62ce801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,13],⟨[0],[1]⟩⟩,[(19162,.vote 1 2),(25385,.vote 5 6),(10419,.wait 1 2 1),(22517,.late 1 6),(22517,.late 1 7)],0x100000025a02449910000001ca52a86410000001b7b0e1f010000002204c03be1000000192a2a5601000000211ec5f34100000016d5fc44010000001c594adc910000001421bb78010000001c594adc910000001421bb780100000016add57d410000000f194c9a0100000005086ede010000000d3ffe4291000000078ca64d010000000a18c0524100000005086ede01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,15],⟨[0],[1]⟩⟩,[(26587,.vote 1 2),(26646,.vote 5 6),(8787,.both 1 2),(18990,.late 1 6),(18990,.late 1 7)],0x1000000200b0525c1000000184127fac1000000175837e4b10000001ca1539e5100000015391524010000001c2e62d0a100000013673deee100000017dbc5ae9100000010fa77500100000017dbc5ae9100000010fa775001000000131637bee10000000cbbd97c01000000043e9dd401000000065decbe01000000043e9dd401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,21],⟨[0],[1]⟩⟩,[(27586,.vote 1 2),(38035,.vote 3 4),(13705,.nested 5 6),(20673,.late 1 7)],0x100000011e6fbb6a100000010a9363f410000000f978623a10000000f978623a10000000d481090a10000000f978623a10000000af89afda10000000b28a0824100000008a9256aa10000000bd1dbe751000000095b3537c1000000095b3537c100000006bbb67261000000018eb6500100000007a884170100000005be63114100000005be63114100000003d4420b81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,23],⟨[0],[1]⟩⟩,[(42893,.vote 1 2),(17773,.vote 5 6),(19667,.late 1 6),(19667,.late 1 7)],0x1000000232ad690010000001c68de25c10000001a6020ec010000001a6020ec0100000015fac61a010000001ec57bbe0100000015fac61a0100000015fac61a0100000011956b480100000015fac61a0100000011956b480100000011956b48010000000d3010760100000004655ad2010000000698083b0100000004655ad201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,29],⟨[0],[1]⟩⟩,[(32715,.vote 1 2),(12180,.vote 5 6),(10354,.both 1 2),(22376,.late 1 6),(22376,.late 1 7)],0x1000000254c2ae0b10000001c1ec7b3810000001b0c50d6210000002190cd5ce1000000188c59f20100000020bf421dc100000016676fc3410000001bef4405c1000000138bfc82010000001bef4405c1000000138bfc8201000000164ad608210000000e8b9f120100000005005d700100000009fc8dd14100000005005d7001000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,5,31,31],⟨[0],[1]⟩⟩,[(47008,.vote 1 2),(13052,.vote 5 6),(19970,.late 1 6),(19970,.late 1 7)],0x100000023aa5348010000001ccdb3be810000001abcf0b0010000001abcf0b00100000016463f64010000001f33a1fc0100000016463f640100000016463f640100000011cf8e180100000016463f640100000011cf8e180100000011cf8e18010000000d58dccc010000000476b14c010000000476b14c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,5,31,63],⟨[0],[1]⟩⟩,[(10314,.height 0),(51293,.vote 1 2),(38394,.late 1 7)],0x10000002253b070010000001e093bba4100000019bec4540100000019bec4540100000015744e46010000001e093a620100000015744e460100000015744e46010000001129d8380100000015744e46010000001129d838010000001129d838010000000cdf622a010000000894ec1c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,1,1],⟨[0],[]⟩⟩,[(18484,.height 6),(35192,.vote 4 5),(18938,.vote 5 6),(5076,.wait 3 4 3),(9379,.nested 4 5),(12383,.nested 5 6),(548,.slope 3 4)],0x10000001074c1ac710000000f64644a410000000dfcd61d410000000dfcd61d410000000b6fd733210000000c458f80810000000a39faa3010000000a39faa301000000082e65c58100000006d15bbee100000004173c0a81000000082e4caa01000000077fc8c2c1000000077fc8c2c100000005fb94bd410000000574318981000000048b8ad241000000048b8ad2410000000368aa67a10000000368b15741000000015d1a1e010000000a51cc257100000008886da54100000008886da54100000006a9fbca2100000006d127088100000005741f3a0100000005741f3a010000000417176b8100000003689a73e1000000015d07ce81000000057424c68100000004715639c100000004715639c100000003416845e100000002ba0f9d01000000020b8bb5c1000000020b8bb5c1000000015d07ce81000000015d0d5b01000000000000000,0x7b58000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,7,1,2],⟨[0],[]⟩⟩,[(11928,.height 6),(2013,.vote 3 4),(42500,.vote 4 5),(29256,.vote 5 6),(2722,.wait 3 4 3),(4560,.nested 4 5),(7021,.both 5 6)],0x10000000a8832b5e10000000a772a22610000000949d2822100000009275f67d100000007e84c32a100000008082c9df100000006e78e0ec100000006ca06d3a100000005a20675a100000004b1a980910000000316f74361000000056a67a50100000004580c74c10000000515341f010000000402d8eec100000003b324949100000002e050bb21000000032bb78cd10000000258e3b3610000000258d750c100000001364f1d210000000502c61f510000000470960da100000003aa374cb100000002a97928d100000001ff191e4100000001a9e3b7c100000000aa59092100000002545ec18100000001ff2b3b8100000000ff9a920100000000aa670c0100000000aa5d2381000000000000000,0x3ef32e91100208008004000080000000,8⟩,
  ⟨⟨[0,0,1,1,7,1,3],⟨[0],[]⟩⟩,[(11576,.height 6),(1996,.vote 3 4),(44041,.vote 4 5),(29329,.vote 5 6),(2485,.wait 3 4 3),(4163,.nested 4 5),(6410,.both 5 6)],0x10000000a519cb2610000000a283c3341000000091c72572100000008fcfeb78100000007c852a01100000007f2464f7100000006d724814100000006bc2f1d01000000059a4ff5c100000004ab3a5b610000000320a6dec10000000539b10a610000000428511cc100000004ebe8522100000003da886481000000039b95c1a100000002c77ad1810000000329c3c3110000000255a8d2f100000002559ccb4100000001428f38410000000412357621000000035f5d5b31000000026e2f3c6100000001d2a24d010000000184d44ec1000000009b886e410000000220736a0100000001d2aab1c100000000e95a28c1000000009b917081000000009b87d0c1000000000000000,0xfbccba442004100080040000800000000,8⟩,
  ⟨⟨[0,0,1,1,7,1,5],⟨[0],[]⟩⟩,[(13100,.height 6),(30746,.vote 1 2),(744,.vote 3 4),(25059,.vote 4 5),(10361,.vote 5 6),(265,.both 1 2),(3875,.both 3 4),(6200,.nested 4 5),(9650,.both 5 6)],0x10000000bb497af810000000a83cab7e1000000095dec7b4100000009b0a77f610000000806f7fdb10000000945725fd100000006b2150f5100000006f8fe8091000000059401272100000004a6043dc100000002c9fca3c100000006979fd081000000053e7daa31000000051d0f08a1000000044f006881000000049f79f17100000002fa1b823100000003195a4f310000000253070aa10000000253070aa100000000edfee14100000005f8abfa6100000004c5fbe95100000003b8026c3100000002ca0483610000000253070aa100000000edfee141000000032eaf56a10000000272feb631000000016505391100000000ee06c0e100000000ee06c0e1000000000000000,0x1eeb18001c000f6800000,8⟩,
  ⟨⟨[0,0,1,1,7,1,7],⟨[0],[]⟩⟩,[(9310,.height 6),(28411,.vote 1 2),(1989,.vote 3 4),(31220,.vote 4 5),(16743,.vote 5 6),(2422,.both 3 4),(3875,.nested 4 5),(6031,.both 5 6)],0x1000000089b40148100000007ee584441000000071179a191000000071179a191000000062692974100000006f3d11f610000000518e2ac810000000518e2ac81000000043d31f42100000003885bda91000000023eb67f2100000004f8c77fe100000003fa728b4100000003fa728b4100000003381affc1000000039bb639f10000000255832571000000025583257100000001c4301c4100000001c434b02100000000d4fd9061000000033d1b1df100000001be3943010000000173e1f1a10000000094bb5e6100000001be4b3c410000000094c286410000000094c62fc1000000000000000,0x7ddb0e00007b40000fbb6910200000000,9⟩,
  ⟨⟨[0,0,1,1,7,1,9],⟨[0],[]⟩⟩,[(9812,.height 6),(25766,.vote 1 2),(8034,.vote 3 4),(34248,.vote 4 5),(13061,.vote 5 6),(2932,.nested 4 5),(6146,.both 5 6)],0x10000000a35f0ae31000000095a1f564100000008634b54e100000008634b54e10000000783aa16f1000000090eb51501000000067f9f0081000000067f9f0081000000053813f64100000002eb1abce100000002a8fde1c1000000046fce6a8100000003bcb7e7a100000003bcb7e7a10000000353dca4a1000000039ba97a1100000002e1e6c7e100000002e1e6c7e1000000022caa0f9100000001479455a100000000eb9e534100000004ea6c9e610000000346f4dd210000000346f4dd21000000027538fc8100000000d1c13b41000000020c484f01000000013a91c901000000013a91c90100000000d1b68601000000000000000,0x1eed3c1c00000ed380007bb3a1000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,7,1,11],⟨[0],[]⟩⟩,[(6544,.height 6),(20759,.vote 1 2),(16830,.vote 2 3),(14210,.vote 3 4),(24907,.vote 4 5),(10694,.vote 5 6),(1956,.nested 4 5),(4099,.both 5 6)],0x10000000866122501000000076703fbb100000006c266742100000005e7f1fe41000000051ebac34100000005f92f392100000004558388410000000444464d61000000037b0f126100000001f23e055100000001c62626a10000000467da0d7100000003500b317100000002c423c37100000002383c5571000000027e300c7100000001ec349c5100000001f697ed2100000001734f1c9100000000da79c271000000009d24a8e1000000022f83393100000001a3a117c1000000008bdcd4e100000000d1db2501000000008be76e01000000000000000,0xf769e00680007b4e00000fbb4f41d30800000000,9⟩,
  ⟨⟨[0,0,1,1,7,1,13],⟨[0],[]⟩⟩,[(10101,.height 6),(26634,.vote 1 2),(7885,.vote 3 4),(33582,.vote 4 5),(12451,.vote 5 6),(3019,.nested 4 5),(6328,.both 5 6)],0x10000000a61a14d0100000009911a89810000000893031c41000000089772a0c100000007abb403e1000000091dbcdc410000000695f3fac100000006b09115c1000000055f5e17810000000300feb98100000002bcf81b01000000058f6723e10000000444e6490100000003d8f40201000000036cfc3cc100000004b77d17a10000000307a8ff2100000002f7a450c1000000023d0d8061000000015125628100000000f281a901000000035fcb46410000000287d91c8100000000d7f4c9010000000143e74fc100000000d7ef8a81000000000000000,0x7bb4f0c0003b58003dd38000000000,8⟩,
  ⟨⟨[0,0,1,1,7,1,15],⟨[0],[]⟩⟩,[(8612,.height 6),(26099,.vote 1 2),(7186,.vote 3 4),(35947,.vote 4 5),(15217,.vote 5 6),(2241,.nested 4 5),(4698,.both 5 6)],0x100000008f3768b21000000085eeec9e100000007827315c100000007827315c100000006c9f15b1100000007e329e74100000005c2909f8100000005c2909f8100000004bc250ec100000002da2165610000000287c9a0c100000004efa15a1100000003aaaad9a100000003aaaad9a100000002ea8ae3e1000000042f81645100000002af4178d100000002af4178d100000001f90296310000000159d20d2100000000f3b8224100000001e0fca80100000000a0595c4100000000a049ef81000000000000000,0x3dda781c00007b4e000003dda7908000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,1,23],⟨[0],[]⟩⟩,[(7591,.height 6),(21920,.vote 1 2),(651,.vote 3 4),(44321,.vote 4 5),(20593,.vote 5 6),(2439,.wait 3 4 3),(2485,.both 5 6)],0x1000000074872f111000000073665bb810000000668fcf5b10000000668fcf5b100000005c0036ce100000005f10256b100000004bfc2169100000004bfc21691000000042721f68100000004722a9e4100000002f5e1b661000000031ff1d66100000002ad7a735100000002ad7a735100000002612cc2510000000214d3ab11000000017c384911000000017c384911000000012fea98110000000239168171000000012e9e6c21000000017d9e8ff10000000098a4de210000000098a6c841000000000000000,0x6f3ac100000000e80000b9a000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,1,31],⟨[0],[]⟩⟩,[(5711,.height 6),(19047,.vote 1 2),(6857,.vote 3 4),(41309,.vote 4 5),(26965,.vote 5 6),(112,.both 5 6)],0x1000000065e590601000000065de0700100000005bab81e0100000005bab81e01000000051717360100000005bab81e010000000473764e010000000473764e0100000003cfd5660100000003280f0201000000028893960100000004618e660100000003c15e190100000003c15e190100000003212dcc0100000003c15e19010000000280fd7f010000000280fd7f0100000001e0cd320100000001e0cd32010000000140d930010000000006e13601000000000000000,0x3da70300000000036a400000ed600000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,1,33],⟨[0],[]⟩⟩,[(26899,.height 6),(7243,.wait 3 4 3),(46005,.nested 4 5),(19853,.successor 5)],0x10000001d3cb42ec10000001613b95c0100000016a6a09c6100000016a6a09c6100000010108d0a0100000017c1fdbf01000000120e938441000000120e9384410000000c5b29498100000002e465e54100000000f454d4010000002157cac5910000001a0d7ff2310000001a0d7ff23100000012c3351ed10000001b31b2d30100000014ca11574100000014ca1157410000000e626fdb81000000042e9f781100000001932ce4010000001bc82434c100000015476fd36100000015476fd3610000000ec6bb720100000016782c270100000010da211d4100000010da211d410000000b3c16138100000001c552af41000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,1,35],⟨[0],[]⟩⟩,[(28703,.height 6),(9491,.wait 3 4 3),(44892,.nested 4 5),(16914,.successor 5)],0x10000001dc4fab6c1000000174806c58100000017514db12100000017514db12100000010dda0ab8100000016a56f1101000000115ac4a201000000115ac4a2010000000c101a330100000003f646a041000000017ac5550100000024f29e38910000001d42660af10000001d42660af100000015922ddd510000001cbf68ca01000000163833330100000016383333010000000fb0fd9c010000000631bd821100000002a2926e01000000156ed211210000000f0fe31a810000000fa1c520010000000a6bd8c0010000000252052d41000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,1,37],⟨[0],[]⟩⟩,[(28641,.height 6),(9481,.wait 3 4 3),(44898,.nested 4 5),(16979,.successor 5)],0x10000001dc0c8c7410000001740147481000000174d01aae1000000174d01aae100000010d93a8e8100000016a349c0010000001158351d810000001158351d810000000c0d207b0100000003f1ac55c10000000176f7360100000024daf80b310000001d2e31fad10000001d2e31fad100000015816bea710000001cab9c6e01000000162788d781000000162788d7810000000fa37541010000000627dfc9b1000000029b4e1401000000156ec206e10000000f0fa300810000000fa345a5810000000a6cd91901000000025164f3c1000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,7,1,39],⟨[0],[]⟩⟩,[(28215,.height 6),(9369,.wait 3 4 3),(44960,.nested 4 5),(17457,.successor 5)],0x10000001da549f5410000001708f28581000000172fe16861000000172fe1686100000010ba78db81000000169d64f601000000114d2da101000000114d2da1010000000bfcf64c0100000003cfa7c1c1000000015c87a2010000002431c284310000001c9ceedd510000001c9ceedd5100000015081b36710000001c261da00100000015b67b310100000015b67b31010000000f46d8c20100000005de73e8b1000000026793e4010000000f0c75d9810000000a77b0fa01000000024a626fc1000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,1,41],⟨[0],[]⟩⟩,[(35594,.height 6),(49644,.nested 4 5),(14762,.successor 5)],0x10000001eb49a740100000018a1c0760100000017b0d3370100000017b0d3370100000010ad0bfa010000001e8bdcc4010000001788158701000000178815870100000010844e4a0100000002a57d8001000000027cbfd0010000002c09b0740100000022c645ef0100000022c645ef010000001982db6a010000002917374fc10000002069da7d010000002069da7d0100000017288a4c8100000006fc06600100000004a80440010000001bbda1940100000014ce392f0100000014ce392f010000000dded0ca01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,1,43],⟨[0],[]⟩⟩,[(1583,.height 4),(53724,.height 6),(29795,.nested 4 5),(14897,.successor 5)],0x10000003411fa5d810000002f13580b010000002b6450a3410000002b6450a34100000022b6a6e9010000002ea5804ea1000000259b4106c1000000262f5d49410000001ced9306c1000000115b5374810000000d047dad010000002ea597a731000000259b548ec1000000262f71cb410000001ceda41dc1000000262f710fc10000001ceda2e5410000001e5febae6100000015b23aa1210000000d048c530100000008adb2e2010000000d0486d4c100000008adaf3881000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,1,45],⟨[0],[]⟩⟩,[(1899,.height 4),(53700,.height 6),(29600,.nested 4 5),(14800,.successor 5)],0x1000000342b2404010000002f34d8b4010000002b794b1f010000002b794b1f0100000022c7723a010000002ebbedcee10000002641bbcd0100000025ad568b010000001cfb8017010000001163c070010000000d0ad054010000002ebbedcee10000002641bbcd0100000025ad568b010000001cfb8017010000002641b8df010000001e6e7721810000001cfb7b350100000015bc9e3c810000000d0ad0540100000008b1e038010000000d0aba5b0100000008b1d19201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,1,47],⟨[0],[]⟩⟩,[(2386,.height 4),(53663,.height 6),(29301,.nested 4 5),(14650,.successor 5)],0x10000003451c75f810000002f68584c010000002b997cb2c10000002b997cb2c100000022e13206010000002f56382481000000265e222fc1000000265e222fc10000001d1102124100000011709cac810000000d147497010000002f56503541000000265e36b1c1000000265e36b1c10000001d11132941000000273d70fee10000001e851eff210000001e851eff2100000015ccccff610000000d14833d0100000008b8577e0100000008b84c8181000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,1,55],⟨[0],[]⟩⟩,[(25720,.height 6),(8528,.wait 3 4 3),(45411,.nested 4 5),(20341,.successor 5)],0x10000001d000e4a0100000015bcc0b381000000167e8c96c1000000167e8c96c10000000ffd0ae38100000016999e2a010000001122fc3cc10000001122fc3cc10000000bac5a4f8100000002fa077d0100000000bf1675010000001fddbc040100000018d4ee15c100000018d4ee15c100000011cc20278100000018919d9a010000001293af71c10000001293af71c10000000c95c14981000000041bebdd810000000133c9f2010000000215bf8c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,1,63],⟨[0],[]⟩⟩,[(38178,.height 6),(49680,.nested 4 5),(12142,.successor 5)],0x10000001f3e294c0100000019c0b66001000000183b27d001000000183b27d00100000011382654010000001f198a4c01000000181688d001000000181688d00100000011138754010000000332235c01000000030d845c0100000030210d74010000002647761c010000002647761c010000001c6ddec4010000002a4f42bc010000002075ab64010000002075ab6401000000169c140c0100000008bab0140100000005d1cab801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,1],⟨[0],[]⟩⟩,[(9735,.height 6),(2910,.vote 3 4),(33246,.vote 4 5),(47964,.vote 5 6),(1169,.wait 3 4 3),(1959,.nested 4 5),(3016,.both 5 6)],0x1000000092d2167310000000978be634100000008575932e10000000827db0a210000000758cfad51000000076faa20a10000000692c739c1000000066a11f241000000058301b981000000043ef57e41000000036376b901000000041c96a421000000031fc6c14100000002fb299601000000024437e741000000021f9abc01000000021f7a9281000000018d260f0100000001edebd061000000020051388100000001aee6a98100000001b71ebfc1000000013b11e4a10000000124c2054100000000fc0cbdc100000000db8f8c8100000000b6ea13f100000000492a9b0100000001003c1a0100000000db9eeec1000000006dd781c100000000493a568100000000492a41c1000000000000000,0x40777ee30020010030001000010000005c000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,2,2],⟨[0],[1]⟩⟩,[(33192,.vote 4 5),(20272,.vote 5 6),(4975,.wait 3 4 3),(9518,.nested 4 5),(12560,.nested 5 6),(18742,.late 1 7),(740,.slope 3 4)],0x10000000ee0a017e10000000facb461010000000e240498e10000000cb38d34610000000b89d87a910000000ae4e759c10000000a5d11ca8100000009213dbd81000000084a732b0100000006e8a8e2d1000000042535ec0100000007893ccfc100000007999d2dd10000000602e67be1000000049b2ce581000000037460c1c100000003745148d10000000161bca4010000000974e37f01000000089d1208e100000006b3c43c910000000586fd8c8100000004253d3f0100000003745148d10000000161bca401000000049ecf41010000000477dc1ce1000000033f6ca2910000000212a5f2810000000161c3f7010000000161b79641000000000000000,0x800000d40000000080000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,7,2,3],⟨[0],[1]⟩⟩,[(31660,.vote 4 5),(18154,.vote 5 6),(4768,.wait 3 4 3),(9637,.nested 4 5),(14796,.both 5 6),(19955,.late 1 7),(1031,.slope 3 4)],0x10000000f4ff0de310000000f7ca196e10000000e3c50b2410000000d0a4860010000000b946dbf610000000b490b6d610000000a78c5fe41000000097275b7c100000008609c370100000006fb1edd21000000043048a881000000083b9073c100000007adf655e100000005feb9480100000004a7812801000000037d9f8141000000037d8cfb6100000001656d8d8100000008a69a7c4100000006b16e50210000000595c68f010000000430538e81000000037d8cfb6100000001656d8d81000000047651d3c10000000333dc6e61000000021834ad410000000165787381000000016569a201000000000000000,0x7680000040000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,5],⟨[0],[1]⟩⟩,[(217,.vote 3 4),(36612,.vote 4 5),(25172,.vote 5 6),(4161,.both 3 4),(6658,.nested 4 5),(10364,.both 5 6),(16816,.late 1 7)],0x10000000dbe725a110000000da04d44e10000000c8502ba710000000c15e4aef10000000aac2957510000000a730282d100000009662c84d10000000906ee31d100000007d53d5c210000000686fcbea10000000439321081000000077f96674100000006e41eab9100000005734cc02100000004549b739100000003437f19a1000000034375f1e1000000019cc6398100000005a2cbc8f10000000507738e11000000036238689100000002feeaafa1000000027f0d2ee100000000ffa59d81000000028855845100000000ff9f74a100000000ff9821a1000000000000000,0xecc000000080000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,7],⟨[0],[1]⟩⟩,[(231,.vote 3 4),(38975,.vote 4 5),(26043,.vote 5 6),(3720,.both 3 4),(5951,.nested 4 5),(9263,.both 5 6),(15818,.late 1 7)],0x10000000d0842c9610000000ceda87a210000000be6062bf10000000b554178410000000a2965d1e10000000a016b6b7100000009045bc221000000088845714100000007877d5761000000064650a42100000004208bf321000000071c6303710000000686fd1271000000052460e1d1000000042db8e1e1000000032316d45100000003232db7b1000000019e099c610000000480442e9100000002ad608241000000023b389d3100000000e478ba610000000245165ca100000000e46f0d8100000000e4815d01000000000000000,0x7660000000200000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,5,7,29,21,0,0,0,0,0] [0,0,1,1,7,2,7,0,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated4) (Vetted.all validated5)) (Vetted.join (Vetted.all validated6) (Vetted.join (Vetted.all validated7) (Vetted.all validated8)))) (Vetted.join (Vetted.join (Vetted.all validated9) (Vetted.join (Vetted.all validated10) (Vetted.all validated11))) (Vetted.join (Vetted.all validated12) (Vetted.join (Vetted.all validated13) (Vetted.all validated14))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated15) (Vetted.all validated16)) (Vetted.join (Vetted.all validated17) (Vetted.join (Vetted.all validated18) (Vetted.all validated19)))) (Vetted.join (Vetted.join (Vetted.all validated20) (Vetted.join (Vetted.all validated21) (Vetted.all validated22))) (Vetted.join (Vetted.all validated23) (Vetted.join (Vetted.all validated24) (Vetted.all validated25)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated26) (Vetted.all validated27)) (Vetted.join (Vetted.all validated28) (Vetted.join (Vetted.all validated29) (Vetted.all validated30)))) (Vetted.join (Vetted.join (Vetted.all validated31) (Vetted.join (Vetted.all validated32) (Vetted.all validated33))) (Vetted.join (Vetted.all validated34) (Vetted.join (Vetted.all validated35) (Vetted.all validated36))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated37) (Vetted.join (Vetted.all validated38) (Vetted.all validated39))) (Vetted.join (Vetted.all validated40) (Vetted.join (Vetted.all validated41) (Vetted.all validated42)))) (Vetted.join (Vetted.join (Vetted.all validated43) (Vetted.join (Vetted.all validated44) (Vetted.all validated45))) (Vetted.join (Vetted.all validated46) (Vetted.join (Vetted.all validated47) (Vetted.all validated48)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H2_R1_H3_R1.H4 := by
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
