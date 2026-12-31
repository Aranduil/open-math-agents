import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H1_R1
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
variable {d w : Word} {x y n c : Nat}
def slow (d : Word) (x y : Nat) (w : Word) := decide (w.idxOf x + 1 < lo d y w)
def F (d : Word) (x y : Nat) : Int := ((orders d).countP (slow d x y) : Int)
theorem card_low (l : n ≤ d.length) (c : Nat) (h : w ∈ orders d) :
    wt n c ≤ last c.testBit w := by
  rw [wt,List.countP_eq_length_filter]
  have z : ((List.range n).filter c.testBit) ⊆ w.take (last c.testBit w) := by
    intro i p
    have q := List.mem_filter.mp p
    have r := every_index h (Nat.lt_of_lt_of_le (List.mem_range.mp q.1) l)
    exact (in_take (orders_ok h).1 r).mpr (member_last (orders_ok h).1 r q.2)
  have f := List.Nodup.length_le_of_subset (List.nodup_range.filter c.testBit) z
  rw [List.length_take] at f
  omega
theorem M_card (l : n ≤ d.length) (c : Nat) : (wt n c : Int)*N d ≤ M d c := by
  unfold M N
  rw [← total_const]
  exact total_le _ (fun _ m => Int.ofNat_le.mpr (card_low l c m))
theorem late_le (a : n-1 ≤ x) (v : x < d.length) (b : d.getD y 0 = c) :
    F d x y ≤ B d n c := by
  unfold F B
  apply Int.ofNat_le.mpr
  apply List.countP_mono_left
  intro w m g
  have t := first_le (every_index m v) (p:=fun i => decide (n-1 ≤ i)) (decide_eq_true a)
  unfold slow lo down at g
  simp only [b,lost,decide_eq_true_eq] at g ⊢
  change w.idxOf x + 1 < last c.testBit w at g
  omega
theorem nonfinal (n : Nat) (j : Nat) (l : n ≤ j)
    (b : j < (crown d).length) (e : (crown d).getD j 0 < 2^(n-1)) (p : 0 < n) :
    j+1 < (crown d).length := by
  rw [crown_length] at b ⊢
  suffices j ≠ d.length by omega
  intro k
  subst j
  rw [List.getD,List.getElem?_eq_getElem (by simp),Option.getD_some,crown_new] at e
  have x := Nat.pow_le_pow_right (by decide : 2>0) l
  have z := Nat.pow_succ 2 (n-1)
  rw [show (n-1).succ = n by omega] at z
  have := Nat.two_pow_pos (n-1)
  omega
theorem witness (p : 1 ≤ n) (b : c < 2^(n-1)) (e : c ∈ (crown d).drop n) :
    ∃ x, n-1 ≤ x ∧ Parallel (crown d) x (x+1) ∧ x+2 < (crown d).length ∧
      (crown d).getD (x+1) 0 = c := by
  obtain ⟨j,l,f⟩ := List.mem_drop_iff_getElem.mp e
  have l' : n+j < (crown d).length := by omega
  have h : (crown d).getD (n+j) 0 = c := by
    rw [List.getD,List.getElem?_eq_getElem l',Option.getD_some,f]
  have z := nonfinal n (n+j) (by omega) l' (by rwa [h]) p
  let x := n+j-1
  have v : n-1 ≤ x := by unfold x;omega
  have a : x+1 = n+j := by unfold x;omega
  refine ⟨x,v,⟨by omega,by omega,?_⟩,by omega,by rwa [a]⟩
  rw [a,h]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide : 2>0) v))
theorem prior (t : Topological d) (v : down d y x = true) (m : w ∈ orders d) :
    w.idxOf x < w.idxOf y := by
  obtain ⟨b,_⟩ := down_small t v
  exact (mem_orders.mp m).2 y b x (by rwa [down_get d b] at v)
theorem stronger (t : Topological d) (v : down d y x = true) :
    N d ≤ H d y-H d x ∧ W d x ≤ H d y-H d x := by
  obtain ⟨b,a⟩ := down_small t v
  have p := total_le (orders d) (f:=fun w => pos w x + 1)
      (g:=fun w => pos w y) (by
        intro w m
        have r := prior t v m
        unfold pos
        omega)
  have u := total_le (orders d) (f:=fun w => (hi d x w : Int) + 1)
      (g:=fun w => pos w y) (by
        intro w m
        have r : hi d x w ≤ w.idxOf y := first_le (every_index m b) v
        unfold pos
        omega)
  have z := mean_identity t (Nat.lt_trans a b)
  rw [total_add,total_add] at z
  rw [total_add,total_const] at p
  change _ = M d (d.getD x 0) + _ at z
  unfold W N H
  omega
end Rank
end

section
namespace Estimate
open Cover Insert Tercio Slots Rank Insert.Census
variable {d : Word} {x y n c : Nat}
def size (d : Word) : ℚ := N d
def h (d : Word) (x : Nat) : ℚ := (H d x : ℚ) / size d
def mark (d : Word) (c : Nat) : ℚ := (M d c : ℚ) / size d
def wait (d : Word) (x : Nat) := h d x - mark d (d.getD x 0)
def rev (d : Word) (x y : Nat) : ℚ := (V d x y : ℚ) / size d
def beta (d : Word) (n c : Nat) : ℚ := (B d n c : ℚ) / size d
def prior (d : Word) (x y : Nat) : ℚ := (F d x y : ℚ) / size d
theorem spos (t : Topological d) : 0 < size d := by
  unfold size
  exact_mod_cast mass_pos t
theorem mark_min (t : Topological d) (l : n ≤ d.length) (c : Nat) :
    (wt n c:ℚ) ≤ mark d c := by
  rw [mark,le_div_iff₀ (spos t),size]
  exact_mod_cast M_card l c
theorem wait_ratio (d : Word) (x : Nat) : wait d x = (W d x:ℚ) / size d := by
  simp only [wait,h,mark,W,Int.cast_sub,sub_div]
def q₀ : ℚ := 100000003/300000000
def err : ℚ := 1/100000000
theorem qdef : q₀ = 1/3+err := by norm_num [q₀,err]
theorem rev_le (t : Topological d) (q : Gap.Rare d) (a : x < y) (b : y < d.length) :
    rev d x y ≤ q₀ := by
  rw [rev,q₀,div_le_div_iff₀ (spos t) (by norm_num : (0:ℚ)<300000000),mul_comm,size,V,N]
  exact_mod_cast q _ _ a b
theorem prior_nn (t : Topological d) (x y : Nat) : 0 ≤ prior d x y := by
  exact div_nonneg (by unfold F;positivity) (spos t).le
theorem prior_le (t : Topological d) (a : n-1 ≤ x) (v : x < d.length) (b : d.getD y 0 = c) :
    prior d x y ≤ beta d n c := by
  apply div_le_div_of_nonneg_right _ (spos t).le
  exact_mod_cast late_le a v b
theorem stronger (t : Topological d) (v : down d y x = true) :
    1 ≤ h d y-h d x ∧ wait d x ≤ h d y-h d x := by
  rw [wait_ratio,h,h,← sub_div,← Int.cast_sub,le_div_iff₀ (spos t),one_mul,
    div_le_div_iff_of_pos_right (spos t),size]
  exact_mod_cast Rank.stronger t v
end Estimate
end

section
namespace Estimate
namespace Chord
def D : ℚ := 211/125
def A : ℚ := 5469/5000
def K : ℚ := 1794/625
def L : ℚ := 20000/27345
def T : ℚ := 60948/27345
def e : ℚ := 4814/375
def b (d : ℚ) : ℚ := 5*(d+3)/6
def z (d : ℚ) : ℚ := (1-L)*d+D-T
def U (d : ℚ) : ℚ := A*(5*b d-6*z d)
def V (d : ℚ) : ℚ := 4*b d-3*z d
def P (d u s : ℚ) := U d * (d+D+s) - V d * (d+K+u)
structure Tranche (u s : ℚ) : Prop where
  short : 2*u/3 ≤ s
  mid : 3*u/4-1/6 ≤ s
  long : u-2*D ≤ s
variable {d u s : ℚ}
theorem signs (l : 3 ≤ d) :
    0 < b d ∧ 0 < z d ∧ 3*z d < b d ∧ 0 < U d ∧
    2*U d/3 ≤ V d ∧ V d ≤ U d := by
  unfold U V z b D L T A
  constructor <;> try linarith
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
theorem vertex_left (l : 3 ≤ d) : 0 ≤ P d 2 (3*2/4-1/6) := by
  unfold P U V z b D L T A K
  linarith only [sq_nonneg (d-3),l]
theorem vertex_right (d : ℚ) : 0 ≤ P d e (3*e/4-1/6) := by
  unfold P U V z b D L T A K e
  linarith only [sq_nonneg (d-30179605349/5479553625)]
theorem ends (l : 3 ≤ d) (p : Tranche u s) : 0 ≤ P d u s := by
  have t := vertex_left l
  have v := vertex_right d
  obtain ⟨_,_,_,a,f,g⟩ := signs l
  unfold P at t v ⊢
  rcases le_total u 2 with m|m
  · linarith only [t,mul_nonneg a.le (sub_nonneg.mpr p.short),
      mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr m)]
  rcases le_total u e with n|n
  · have z₁ := mul_nonneg a.le (sub_nonneg.mpr p.mid)
    rcases le_total (V d) (3*U d/4) with r|r
    · linarith only [t,z₁,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr m)]
    · linarith only [v,z₁,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr n)]
  · have w := mul_nonneg a.le (sub_nonneg.mpr p.long)
    have r := mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr n)
    simp only [D,e] at v w r ⊢
    linarith only [v,w,r]
theorem origin (d : ℚ) (p : Tranche u s) :
    0 ≤ A*5*(L*d+T+s) - 4*(d+K+u) := by
  unfold A L T K
  linarith only [p.short,p.mid]
end Chord
end Estimate
end

section
namespace Estimate.Chord
variable {d u s B x M j Y X m : ℚ}
theorem mix {a w f y b z : ℚ} (ha : 0 < a) (hz : 0 < z)
    (hy : 0 ≤ y) (small : b*y ≤ z) (left : 0 ≤ a*5*w - 4*f)
    (right : 0 ≤ a*(5*b-6*z)*(w+z) - (4*b-3*z)*f) :
    (4-3*y)*f ≤ a*(5-6*y)*(w+b*y) := by
  have p := mul_nonneg (sub_nonneg.mpr small) left
  have q := mul_nonneg hy right
  have t := mul_nonneg (mul_nonneg (mul_nonneg ha.le hy) hz.le) (sub_nonneg.mpr small)
  apply le_of_mul_le_mul_left _ hz
  linarith only [p,q,t]
theorem chord (l : 3 ≤ d) (p : Tranche u s) (nonneg : 0 ≤ B) (small : b d*B ≤ z d) :
    (4-3*B)*(d+K+u) ≤ A*(5-6*B)*(L*d+T+s+b d*B) := by
  have g : L*d+T+s+z d = d+D+s := by unfold z;ring
  obtain ⟨_,hz,_⟩ := signs l
  exact mix (by norm_num [A]) hz nonneg small (origin _ p) (by rw [g];exact ends l p)
theorem chord_shift (l : 3 ≤ d) (p : Tranche u s) (nonneg : 0 ≤ B)
    (small : b d*B ≤ z d) (low : 0 ≤ m) :
    (4-3*B)*(d+K+u-m) ≤ A*(5-6*B)*(L*d+T+s+b d*B-L*m) := by
  have r := chord l p nonneg small
  have t : 0 ≤ (4-3*B)-A*(5-6*B)*L := by
    unfold A L
    linarith
  linarith only [r, mul_nonneg t low]
theorem threshold (l : 3 ≤ d) (small : b d*B ≤ z d) : B ≤ 1/3 := by
  obtain ⟨hb,_,hz,_⟩ := signs l
  apply le_of_mul_le_mul_left _ hb
  linarith
theorem threshold12 (l : 3 ≤ d) (gs : d ≤ 12) (small : b d*B ≤ z d) : B ≤ 1/4 := by
  obtain ⟨hb,_⟩ := signs l
  apply le_of_mul_le_mul_left _ hb
  have cz : z d ≤ b d*(1/4) := by unfold z L D T b;linarith
  exact small.trans cz
theorem delayed (ub : B ≤ 1/3) (right : A*Y ≤ x+2+D-453/1000+(A-1)*M)
    (gap : (1-3*B)*(X-M) ≤ (4-3*B)*(Y-X-1/3)) :
    A*(5-6*B)*(X-M) ≤ (4-3*B)*(x+K-M) := by
  have t := mul_le_mul_of_nonneg_left right (show 0 ≤ 4-3*B by linarith)
  simp only [A,D] at t ⊢
  unfold K
  linarith only [t,gap]
theorem medium (p : Tranche (x-j) (X-Y)) (low : m ≤ M) (l : 3 ≤ j-m)
    (nonneg : 0 ≤ B) (small : b (j-m)*B ≤ z (j-m))
    (h : A*(5-6*B)*(X-M) ≤ (4-3*B)*(x+K-M)) :
    Y ≤ L*j+T+(1-L)*M+b (j-m)*B := by
  have q := chord_shift l p nonneg small (sub_nonneg.mpr low)
  have f : 0 < A*(5-6*B) := mul_pos (by norm_num [A]) (by linarith [threshold l small])
  apply le_of_mul_le_mul_left _ f
  linarith only [q,h]
def fee (d : ℚ) : ℚ := if d < 3 then 0 else b d
theorem result {R H : ℚ} (p : Tranche (x-j) (X-H)) (low : m ≤ M)
    (lo : 0 ≤ B) (up : B ≤ R) (top : H ≤ j+D)
    (right : A*Y ≤ x+2+D-453/1000+(A-1)*M)
    (gap : B ≤ 1/4 → (1-3*B)*(X-M) ≤ (4-3*B)*(Y-X-1/3))
    (gs : j-m ≤ 12) (small : j-m ≤ 2 ∨ 3 ≤ j-m) :
    H ≤ L*j+T+(1-L)*M+fee (j-m)*R := by
  have r : 0 ≤ 1-L := by norm_num [L]
  have v := mul_nonneg r (sub_nonneg.mpr low)
  rcases small with small|large
  · rw [fee,if_pos (by linarith)]
    simp only [L,D,T] at top v ⊢
    linarith only [top,v,small]
  rw [fee,if_neg (not_lt.mpr large)]
  have g := mul_le_mul_of_nonneg_left up (signs large).1.le
  rcases le_total (z (j-m)) (b (j-m)*B) with big|tiny
  · unfold z at big
    linarith only [top,v,big,g]
  have w := threshold large tiny
  have k := medium p low large lo tiny (delayed w right (gap (threshold12 large gs tiny)))
  linarith only [k,g]
end Estimate.Chord
end

section
namespace Estimate
open Cover Insert Tercio Slots Insert.Census Balance Rank Chord
structure Local (d : Word) : Prop where
  displacement : ∀ i, i < d.length →
    -D ≤ h d i-((i:ℚ)+1) ∧ h d i-((i:ℚ)+1) ≤ D
  first : d.count 0 = 2 → h d 0 ≤ 3/2+3*err
  shortWait : ∀ i, i < d.length → wait d i ≤ 25
  whole : ∀ i j, i < j → j < d.length →
    2*((j:ℚ)-i)/3-8*((j:ℚ)-i)*err ≤ h d j-h d i ∧
      3*((j:ℚ)-i)/4-1/6-8*((j:ℚ)-i)*err ≤ h d j-h d i
  both : ∀ i j, Parallel d i j →
    387/1000+147/2000*(wait d i+wait d j) ≤ h d j-h d i
  one : ∀ i j, Parallel d i j → ∀ k, k=i ∨ k=j →
    453/1000+469/5000*wait d k ≤ h d j-h d i
  slope : ∀ i j, Parallel d i j → 7/3-5*rev d i j-err ≤ h d j-h d i
structure Delay (d : Word) : Prop where
  nested : ∀ i j, Parallel d i j → InMask (d.getD j 0) (d.getD i 0) →
    i < 12 → 1/3+(h d i-mark d (d.getD j 0)+(Rank.between d i j:ℚ))/4-100*err ≤ h d j-h d i
  lag : ∀ i j, Parallel d i j → prior d i j ≤ 1/4 →
    (1-3*prior d i j)*(h d i-mark d (d.getD j 0)) ≤
      (4-3*prior d i j)*(h d j-h d i-1/3+130*err)
variable {d : Word} {x y n j c : Nat}
theorem stretch (u : Local d) (a : j ≤ x) (g : x < d.length) :
    Tranche (((x:ℚ)+1)-((j:ℚ)+1)) (h d x-130*err-(h d j-226*err)) := by
  rcases Nat.eq_or_lt_of_le a with p|p
  · subst j
    unfold err
    constructor <;> linarith [show 0 ≤ D by norm_num [D]]
  obtain ⟨v,w⟩ := u.whole j x p g
  have r := (u.displacement j (by omega)).2
  have l := (u.displacement x g).1
  unfold D at r l
  unfold err at v w ⊢
  rcases Nat.lt_or_ge (12+j) x with hi|lo
  · have hh : (13:ℚ)+j ≤ x := by exact_mod_cast (show 13+j ≤ x by omega)
    constructor <;> first | linarith | unfold D;linarith
  · have hh : (x:ℚ) ≤ 12+j := by exact_mod_cast lo
    constructor <;> first | linarith | unfold D;linarith
theorem next (t : Topological d) (u : Local d) (g : x+2 < d.length) :
    A*h d (x+1) ≤ (x:ℚ)+1+2+D-453/1000+(A-1)*mark d (d.getD (x+1) 0) := by
  have v : 453/1000+469/5000*wait d (x+1) ≤ h d (x+2)-h d (x+1) := by
    cases b : down d (x+2) (x+1) with
    | false => exact u.one _ _ ⟨by omega,g,b⟩ _ (.inl rfl)
    | true =>
      obtain ⟨l,r⟩ := Estimate.stronger t b
      linarith
  have p := (u.displacement _ g).2
  rw [Nat.cast_add,Nat.cast_ofNat] at p
  unfold wait at v
  unfold A
  linarith only [p,v]
theorem fee_factor (n c j : Nat) :
    fee ((j:ℚ)-wt n c) = (factor n c j : ℚ)/6 := by
  unfold fee Rank.factor b
  simp only
  by_cases a : j-wt n c < 3
  · have u : j < 3+wt n c := by omega
    have v : (j:ℚ) < 3+wt n c := by exact_mod_cast u
    rw [if_pos (by linarith),if_pos a]
    simp
  · have u : 3+wt n c ≤ j := by omega
    have v : 3+(wt n c:ℚ) ≤ j := by exact_mod_cast u
    rw [if_neg (by linarith),if_neg a]
    push_cast [Nat.cast_sub (by omega : wt n c ≤ j)]
    rfl
theorem delayed_bound (t : Topological (crown d)) (u : Local (crown d))
    (v : Delay (crown d)) (p : 1 ≤ j) (q : j ≤ n) (b : c < 2^(n-1))
    (l : c ∈ (crown d).drop n) (size12 : n ≤ 12) :
    h (crown d) (j-1) ≤ L*(j:ℚ)+T+(1-L)*mark (crown d) c+
      (factor n c j : ℚ)/6*beta (crown d) n c + 300*err := by
  obtain ⟨x,a,r,z,f⟩ := Rank.witness (Nat.le_trans p q) b l
  have s := stretch u (j:=j-1) (x:=x) (by omega) (by omega)
  have w := (u.displacement (j-1) (by omega)).2
  have e : ((j-1:Nat):ℚ)+1 = j := by
    rw [Nat.cast_sub p,Nat.cast_one,sub_add_cancel]
  rw [e] at s w
  have g := next t u z
  have m := v.lag _ _ r
  rw [f] at g m
  rw [← fee_factor]
  have fee_ok : h (crown d) (j-1)-226*err ≤
      L*(j:ℚ)+T+(1-L)*mark (crown d) c+fee ((j:ℚ)-wt n c)*beta (crown d) n c := by
    refine Chord.result s (mark_min t (by omega) c) (prior_nn t _ _)
      (prior_le t a (by omega) f) (by unfold err;linarith only [w]) g ?_ ?_ ?_
    · intro small
      have l1 := m small
      have l2 : 0 ≤ (1-3*prior (crown d) x (x+1))*err :=
        mul_nonneg (by linarith) (by norm_num [err])
      linarith only [l1,l2]
    · have h12 : (j:ℚ) ≤ 12 := by exact_mod_cast (show j ≤ 12 by omega)
      linarith [Nat.cast_nonneg (α:=ℚ) (wt n c)]
    by_cases h : j ≤ 2+wt n c
    · have k : (j:ℚ) ≤ 2+wt n c := by exact_mod_cast h
      exact .inl (by linarith)
    · have k : (3:ℚ)+wt n c ≤ j := by exact_mod_cast (show 3+wt n c ≤ j by omega)
      exact .inr (by linarith)
  unfold err at fee_ok ⊢
  linarith only [fee_ok]
end Estimate
end

section
namespace Estimate
open Cover Insert Tercio Slots Insert.Census Balance Rank Chord
variable {d : Word}
theorem close_int (t : Topological d) (u : Local d) : Tight d := by
  intro i a
  obtain ⟨l,r⟩ := u.displacement i a
  have p := spos t
  unfold D h at l r
  field_simp at l r
  unfold size at l r
  suffices -(211:ℚ)*N d ≤ 125*((H d i:ℚ)-((i:ℚ)+1)*N d) ∧
      125*((H d i:ℚ)-((i:ℚ)+1)*N d) ≤ 211*N d by exact_mod_cast this
  constructor <;> linarith
theorem first_int (t : Topological d) (u : Local d) (a : d.count 0 = 2) :
    200000000*H d 0 ≤ 300000006*N d := by
  have p := spos t
  have z := u.first a
  unfold h err at z
  field_simp at z
  unfold size at z
  suffices 200000000*(H d 0:ℚ) ≤ 300000006*(N d:ℚ) by exact_mod_cast this
  linarith only [z]
theorem low_top (d : Word) (c : Nat) (small : c < 8) :
    M d c ≤ H d 0 + H d 1 + H d 2 := by
  unfold M H
  rw [← total_add,← total_add]
  apply total_le
  intro w m
  have a : last c.testBit w ≤ w.idxOf 0 + w.idxOf 1 + w.idxOf 2 + 3 := by
    apply (last_le (orders_ok m).1).mpr
    intro x _ v
    have low : x < 3 := by
      by_contra neg
      have off := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (show c < 2 ^ 3 from small)
          (Nat.pow_le_pow_right (by decide : 2>0) (by omega : 3 ≤ x)))
      rw [v] at off
      contradiction
    have k : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases k with rfl|rfl|rfl <;> omega
  unfold pos
  omega
theorem early (t : Topological d) (u : Local d) (many : 3 ≤ d.length) : Gap.Early d := by
  intro i hi b
  have cost := u.shortWait i hi
  rw [wait_ratio] at cost
  have p := spos t
  rw [div_le_iff₀ p,size] at cost
  have x : W d i ≤ 25*N d := by exact_mod_cast cost
  have small : d.getD i 0 < 8 := by simpa [List.getD,hi] using b
  have y := low_top d _ small
  have z := close_int t u
  have r := (z 0 (by omega)).2
  have s := (z 1 (by omega)).2
  have f := (z 2 (by omega)).2
  change H d i ≤ 37*N d
  unfold W at x
  have pos := mass_pos t
  norm_num at r s f
  omega
theorem pairs_int (t : Topological d) (u : Local d) (v : Delay d) : Pairs d := by
  have p := spos t
  constructor
  · intro i j a b
    obtain ⟨l,r⟩ := u.whole i j a b
    unfold h err at l r
    field_simp at l r
    unfold size at l r
    suffices 3*12500000*((H d j:ℚ)-H d i)+3*((j:ℚ)-i)*N d ≥ 2*12500000*((j:ℚ)-i)*N d ∧
        12*12500000*((H d j:ℚ)-H d i)+12*((j:ℚ)-i)*N d ≥ 12500000*(9*((j:ℚ)-i)-2)*N d by
      rw [Int.natCast_sub a.le]
      exact_mod_cast this
    constructor <;> linarith
  · intro i j a e k
    have r := v.nested _ _ a e k
    unfold h mark err at r
    field_simp at r
    unfold size at r
    suffices 12*1000000*((H d j:ℚ)-H d i)+12*N d ≥
        1000000*(4*N d+3*((H d i:ℚ)-M d (d.getD j 0)+(Rank.between d i j:ℚ)*N d)) by
      exact_mod_cast this
    linarith
  · intro i j a
    have r := u.both _ _ a
    rw [wait_ratio,wait_ratio,h,h] at r
    field_simp at r
    unfold size at r
    suffices 2000*((H d j:ℚ)-H d i) ≥ 774*N d+147*((W d i:ℚ)+W d j) by
      exact_mod_cast this
    linarith
  · intro i j a k g
    have r := u.one _ _ a k g
    rw [wait_ratio,h,h] at r
    field_simp at r
    unfold size at r
    suffices 5000*((H d j:ℚ)-H d i) ≥ 2265*N d+469*(W d k:ℚ) by exact_mod_cast this
    linarith
  · intro i j a
    have r := u.slope _ _ a
    unfold h rev err at r
    field_simp at r
    unfold size at r
    suffices 100000000*(3*((H d j:ℚ)-H d i)+15*(Rank.V d i j:ℚ))+3*N d ≥ 700000000*N d by exact_mod_cast this
    linarith
theorem assemble (t : Topological (crown d)) (u : Local (crown d))
    (v : Delay (crown d)) (many : 3 ≤ (crown d).length) : Facts (crown d) := by
  refine ⟨close_int t u,first_int t u,early t u many,pairs_int t u v,?_⟩
  intro n c j a b e r lim
  have p := spos t
  have z := delayed_bound t u v a b e r lim
  unfold h L T mark beta err at z
  field_simp at z
  unfold size at z
  unfold Late
  suffices 1000000*(6*27345*(H (crown d) (j-1):ℚ)) ≤
      1000000*(6*(20000*(j:ℚ)+60948)*N (crown d) +
      6*7345*(M (crown d) c:ℚ) + 27345*(Rank.factor n c j:ℚ)*B (crown d) n c) + 3*6*27345*N (crown d) by
    exact_mod_cast this
  linarith only [z]
def Requirements : Prop := ∀ d : Word, Topological d → Gap.Rare d → 4 ≤ d.length →
  Local (raiseBy 100 d) ∧ Delay (raiseBy 100 d)
theorem sufficient (u : Requirements) : Inputs := by
  intro d t q l
  obtain ⟨a,b⟩ := u d t q l
  exact assemble (d:=raiseBy 99 d) (raise_rare t q 100).1 a b (by simp only [crown_length,raiseBy_length];omega)
end Estimate
end

section
namespace Rank
open Cover Insert Tercio Slots Insert.Census Balance
variable {d w : Word} {x y : Nat}
def apart (x y k : Nat) (w : Word) : Bool := decide (w.idxOf y = w.idxOf x+k)
def distance (d : Word) (x y k : Nat) : Int := ((orders d).countP (apart x y k) : Int)
def minus (w : Word) (x y : Nat) := (w.idxOf x-w.idxOf y:Nat)
def debt (d : Word) (x y : Nat) : Int :=
  total (orders d) (fun w => (minus w x y : Int))
theorem no_delay (t : Topological d)
    (b : InMask (d.getD y 0) (d.getD x 0)) : F d x y = 0 := by
  unfold F
  rw [List.countP_eq_zero.mpr]
  · rfl
  intro w m
  have v : lo d y w ≤ w.idxOf x := by
    apply (last_le (orders_ok m).1).mpr
    intro i _ g
    exact prior t (x:=i) (y:=x) (b i g) m
  simp only [slow,decide_eq_true_eq]
  omega
theorem adjacent_vote (d : Word) (x y : Nat) : distance d y x 1 ≤ V d x y := by
  unfold distance V
  apply Int.ofNat_le.mpr
  apply List.countP_mono_left
  intro w _ g
  simp only [apart,vote,decide_eq_true_eq] at g ⊢
  omega
end Rank
end

section
namespace Estimate
open Cover Insert Tercio Slots Rank Insert.Census
def atom (d : Word) (x y k : Nat) : ℚ := (distance d x y k : ℚ) / size d
def loss (d : Word) (x y : Nat) : ℚ := (debt d x y : ℚ) / size d
structure Control (p a B m R X G : ℚ) : Prop where
  positive : 0 < a
  limit : (m+1)*a ≤ p
  cost : a*R ≤ p^2-m*p*a/2
  left : a*(X+B) ≤ 2*a*R+(1-p-B)*p
  right : (1-p)*(1-p-B)+(1-p+B)*a ≤ 2*a*(G+R)
abbrev Limits (d : Word) (x y : Nat) :=
  Control (rev d x y) (atom d x y 1) (prior d x y) (Rank.between d x y)
    (loss d x y) (h d x-mark d (d.getD y 0)) (h d y-h d x)
end Estimate
end

section
noncomputable section
namespace Pivot
open Finset Balance
abbrev Points := Finset ℕ
abbrev Seq := List ℕ
abbrev Rel := ℕ → ℕ → Prop
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
def laws (r : Rel) (S : Points) : Finset Seq := by
  classical
  exact S.toList.permutations.toFinset.filter (fun w => w.Pairwise (fun i j => ¬r j i))
def mass (r : Rel) (S : Points) : ℚ := #(laws r S)
theorem legal : w ∈ laws r S ↔ w.Perm S.toList ∧ w.Pairwise (fun i j => ¬r j i) := by
  classical
  simp [laws,List.mem_permutations]
theorem strong (s : Strict r) : w ∈ laws r S ↔ Ext r S.toList w := by
  rw [legal,Balance.Ext]
  exact ⟨fun h => ⟨h.1,(top_iff s (h.1.nodup_iff.mpr S.nodup_toList)).mpr h.2⟩,
    fun h => ⟨h.1,(top_iff s (h.1.nodup_iff.mpr S.nodup_toList)).mp h.2⟩⟩
theorem mass_pos (s : Strict r) (S : Points) : 0 < mass r S := by
  obtain ⟨w,z⟩ := Balance.exists_ext s S.nodup_toList
  have p := Finset.card_pos.mpr (show (laws r S).Nonempty from ⟨w,(strong s).mpr z⟩)
  unfold mass
  exact_mod_cast p
theorem nd (a : w ∈ laws r S) : w.Nodup :=
  (legal.mp a).1.nodup_iff.mpr S.nodup_toList
theorem inside (a : w ∈ laws r S) : x ∈ w ↔ x ∈ S := by
  rw [(legal.mp a).1.mem_iff,Finset.mem_toList]
theorem length (a : w ∈ laws r S) : w.length = S.card := by
  rw [(legal.mp a).1.length_eq,Finset.length_toList]
end Pivot
end
end

section
noncomputable section
namespace Pivot
open Finset Balance
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
def Free (r : Rel) (S : Points) (x : ℕ) := ∀ i ∈ S, ¬r i x
theorem form : w ∈ laws r S ↔ w.Nodup ∧ (∀ i, i ∈ w ↔ i ∈ S) ∧
    w.Pairwise (fun i j => ¬r j i) := by
  constructor
  · intro h
    exact ⟨nd h,fun _ => inside h,(legal.mp h).2⟩
  · rintro ⟨n,e,p⟩
    exact legal.mpr ⟨(List.perm_ext_iff_of_nodup n S.nodup_toList).mpr
      (by intro i;rw [e,mem_toList]),p⟩
theorem start (s : Strict r) :
    x::w ∈ laws r S ↔ x ∈ S ∧ Free r S x ∧ w ∈ laws r (S.erase x) := by
  rw [form,List.nodup_cons,List.pairwise_cons,form]
  constructor
  · rintro ⟨⟨a,n⟩,e,g,p⟩
    have q : ∀ i, i ∈ w ↔ i ∈ S.erase x := by
      intro i
      rw [mem_erase,← e,List.mem_cons]
      by_cases h : i = x
      · simp [h,a]
      · simp [h]
    refine ⟨(e x).mp (by simp),?_,n,q,p⟩
    intro i hi
    rcases List.mem_cons.mp ((e i).mpr hi) with rfl|b
    · exact s.irrefl _
    · exact g i b
  · rintro ⟨hx,f,n,e,p⟩
    refine ⟨⟨by simp [e],n⟩,?_,fun i hi => f i (mem_erase.mp ((e i).mp hi)).2,p⟩
    intro i
    rw [List.mem_cons,e,mem_erase]
    by_cases h : i = x
    · simp [h,hx]
    · simp [h]
theorem nil_law (r : Rel) : laws r ∅ = {[]} := by
  ext w
  simp [legal]
  rintro rfl; simp
@[simp] theorem mass_empty (r : Rel) : mass r ∅ = 1 := by simp [mass,nil_law]
theorem nonempty_word (h : S.Nonempty) (a : w ∈ laws r S) : w ≠ [] := by
  obtain ⟨x,g⟩ := h
  exact List.ne_nil_of_mem ((inside a).mpr g)
def front (w : Seq) : ℕ := w.headD 0
def choices (r : Rel) (S : Points) := by
  classical
  exact S.filter (Free r S)
@[simp] theorem selected : x ∈ choices r S ↔ x ∈ S ∧ Free r S x := by
  classical
  simp [choices]
theorem by_first (s : Strict r) (h : S.Nonempty) (f : Seq → ℚ) :
    (∑ w ∈ laws r S, f w) = ∑ x ∈ choices r S, ∑ v ∈ laws r (S.erase x), f (x::v) := by
  have g : ∀ w ∈ laws r S, front w ∈ choices r S := by
    intro w a
    cases w with
    | nil => exact False.elim (nonempty_word h a rfl)
    | cons x w =>
      obtain ⟨p,q,_⟩ := (start s).mp a
      exact selected.mpr ⟨p,q⟩
  rw [← sum_fiberwise_of_maps_to g]
  apply sum_congr rfl
  intro i hi
  obtain ⟨p,q⟩ := selected.mp hi
  symm
  apply sum_bij (fun v _ => i::v)
  · intro v m
    exact mem_filter.mpr ⟨(start s).mpr ⟨p,q,m⟩,rfl⟩
  · intro v _ w _ a
    exact (List.cons.inj a).2
  · intro w a
    obtain ⟨m,e⟩ := mem_filter.mp a
    cases w with
    | nil => exact False.elim (nonempty_word h m rfl)
    | cons x v =>
      change x=i at e
      subst x
      exact ⟨v,((start s).mp m).2.2,rfl⟩
  · intros; rfl
theorem count_first (s : Strict r) (h : S.Nonempty) :
    mass r S = ∑ x ∈ choices r S, mass r (S.erase x) := by
  simpa [mass] using by_first s h (fun _ => 1)
open scoped Classical in
def first (r : Rel) (S : Points) (x : ℕ) :=
  if Free r S x then mass r (S.erase x) / mass r S else (0:ℚ)
theorem first_eq (f : Free r S x) :
    first r S x = mass r (S.erase x) / mass r S := by simp [first,f]
theorem first_zero (f : ¬Free r S x) : first r S x = 0 := by simp [first,f]
theorem first_nn (s : Strict r) (S : Points) (x : ℕ) : 0 ≤ first r S x := by
  unfold first
  split
  · exact (div_pos (mass_pos s _) (mass_pos s _)).le
  · exact le_rfl
theorem sum_choices (r : Rel) (S : Points) (f : ℕ → ℚ) :
    (∑ x ∈ S, first r S x * f x) =
    (∑ x ∈ choices r S, mass r (S.erase x) * f x) / mass r S := by
  classical
  rw [choices,sum_filter,sum_div]
  apply sum_congr rfl
  intro x _
  by_cases a : Free r S x
  · simp [a,first,div_mul_eq_mul_div]
  · simp [a,first]
theorem dist (s : Strict r) (h : S.Nonempty) : ∑ x ∈ S, first r S x = 1 := by
  simpa [← count_first s h,(mass_pos s S).ne'] using sum_choices r S (fun _ => 1)
end Pivot
end
end

section
noncomputable section
namespace Pivot
open Finset Balance
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
theorem Free.mono (a : Free r T x) (h : S ⊆ T) : Free r S x :=
  fun i m => a i (h m)
theorem Free.insert_self (a : Free r S x) (s : Strict r) : Free r (insert x S) x := by
  intro i m
  rcases mem_insert.mp m with rfl|e
  · exact s.irrefl _
  · exact a i e
theorem Free.insert (a : Free r S x) (b : ¬r y x) : Free r (insert y S) x := by
  intro i m
  rcases mem_insert.mp m with rfl|e
  · exact b
  · exact a i e
theorem Free.erase (a : Free r S x) (y : ℕ) : Free r (S.erase y) x :=
  a.mono (erase_subset _ _)
def step (hit : ℕ → Bool) (f : Points → ℚ) (S : Points) (x : ℕ) :=
  if hit x then 0 else f (S.erase x)
def Walker (r : Rel) (hit : ℕ → Bool) (f : Points → ℚ) (S : Points) :=
  f S = 1+∑ x ∈ S, first r S x * step hit f S x
theorem walk {b : ℕ} {hit : ℕ → Bool} {f : Points → ℚ} (s : Strict r) (fresh : b ∉ S)
    (miss : hit b = false) (z : 0 ≤ f S)
    (left : Walker r hit f S) (right : Walker r hit f (insert b S))
    (mon : ∀ i ∈ S, first r (insert b S) i ≤ first r S i)
    (smaller : ∀ i ∈ S, Free r S i → hit i = false → f (S.erase i) ≤ f S)
    (larger : ∀ i ∈ S, Free r (insert b S) i → hit i = false →
      f (S.erase i) ≤ f (insert b (S.erase i))) :
    f S ≤ f (insert b S) := by
  have v := dist s (insert_nonempty b S)
  rw [sum_insert fresh] at v
  have u : ∀ i ∈ S, first r S i * step hit f S i ≤
      first r (insert b S) i * step hit f (insert b S) i +
      (first r S i - first r (insert b S) i)*f S := by
    intro i p
    have weak : step hit f S i ≤ f S ∨ first r S i = 0 := by
      by_cases g : Free r S i
      · left
        cases e : hit i
        · simpa only [step,e,Bool.false_eq_true,ite_false] using smaller i p g e
        · simpa [step,e] using z
      · exact .inr (first_zero g)
    have h : first r (insert b S) i * step hit f S i ≤
        first r (insert b S) i * step hit f (insert b S) i := by
      by_cases g : Free r (insert b S) i
      · apply mul_le_mul_of_nonneg_left _ (first_nn s _ _)
        have ne : b ≠ i := by rintro rfl;contradiction
        rw [step,step,erase_insert_of_ne ne]
        split
        · exact le_rfl
        · next a => exact larger i p g (Bool.eq_false_iff.mpr a)
      · simp [first_zero g]
    rcases weak with t|t
    · linarith only [h,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr (mon i p))]
    · have a := (first_nn s (insert b S) i).antisymm ((mon i p).trans t.le)
      simp [t,← a]
  have k := sum_le_sum u
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib] at k
  unfold Walker at left right
  have j : step hit f (insert b S) b = f S := by simp [step,miss,erase_insert fresh]
  rw [sum_insert fresh,j] at right
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    simp only [sum_empty,add_zero] at right v
    rw [v] at right
    linarith
  rw [dist s h,show 1-(∑ x ∈ S, first r (insert b S) x) = first r (insert b S) b by
    linarith only [v]] at k
  linarith only [k,left,right]
end Pivot
end
end

section
noncomputable section
namespace Pivot
open Finset Balance
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
def gain (r : Rel) (a : ℕ) (S : Points) := mass r (insert a S) / mass r S
open scoped Classical in
def above (r : Rel) (a i : ℕ) : Bool := decide (r a i)
theorem gain_pos (s : Strict r) (a : ℕ) (S : Points) : 0 < gain r a S :=
  div_pos (mass_pos s _) (mass_pos s _)
theorem first_opp (_s : Strict r) (m : x ∈ S) (f : Free r S x) :
    first r S x = (gain r x (S.erase x))⁻¹ := by
  rw [first_eq f,gain,insert_erase m,inv_div]
theorem children {a : ℕ} (s : Strict r) (z : Free r S a) :
    choices r (insert a S) = insert a ((choices r S).filter (fun i => above r a i = false)) := by
  classical
  ext i
  simp only [selected,mem_insert,mem_filter,above,decide_eq_false_iff_not]
  constructor
  · intro h
    rcases h.1 with k|k
    · exact .inl k
    · exact .inr ⟨⟨k,h.2.mono (subset_insert _ _)⟩,h.2 a (mem_insert_self _ _)⟩
  · rintro (rfl|⟨⟨k,b⟩,g⟩)
    · exact ⟨.inl rfl,z.insert_self s⟩
    · exact ⟨.inr k,b.insert g⟩
theorem gain_walk {a : ℕ} (s : Strict r) (fresh : a ∉ S) (z : Free r S a) :
    Walker r (above r a) (gain r a) S := by
  have E : mass r (insert a S) = mass r S +
      ∑ i ∈ choices r S, mass r (S.erase i) * step (above r a) (gain r a) S i := by
    have ne : a ∉ ((choices r S).filter (fun i => above r a i = false)) := by simp [fresh]
    rw [count_first s (insert_nonempty a S),children s z,sum_insert ne,erase_insert fresh,
      sum_filter]
    congr 1
    apply sum_congr rfl
    intro i p
    have different : a ≠ i := by rintro rfl;exact fresh (selected.mp p).1
    rw [erase_insert_of_ne different,step]
    cases e : above r a i
    · simp only [ite_true,Bool.false_eq_true,ite_false,gain]
      field_simp [(mass_pos s (S.erase i)).ne']
    · simp
  rw [Walker,sum_choices,gain,E,add_div,div_self (mass_pos s _).ne']
theorem gain_up (s : Strict r) (S : Points) (a b : ℕ)
    (fa : a ∉ S) (fb : b ∉ S) (ne : a ≠ b)
    (la : Free r (insert b S) a) (lb : Free r (insert a S) b) :
    gain r a S ≤ gain r a (insert b S) := by
  classical
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    have f : a ∉ insert b S := by simp [ne,fa]
    have z : Free r S a := la.mono (subset_insert _ _)
    have d : Free r S b := lb.mono (subset_insert _ _)
    have miss : above r a b = false := by simp [above,lb a (mem_insert_self _ _)]
    apply walk s fb miss (gain_pos s a S).le (gain_walk s fa z) (gain_walk s f la)
    · intro i p
      by_cases h : Free r (insert b S) i
      · have g := h.mono (subset_insert b S)
        have v := show i ∈ insert b S from mem_insert_of_mem p
        have o : i ≠ b := by rintro rfl;contradiction
        rw [first_opp s v h,first_opp s p g,erase_insert_of_ne o.symm]
        apply (inv_le_inv₀ (gain_pos s _ _) (gain_pos s _ _)).mpr
        apply ih _ (erase_ssubset p) i b (notMem_erase _ _) (by simp [fb]) o
        · exact h.mono (insert_subset_insert _ (erase_subset _ _))
        · rw [insert_erase p]; exact d
      · rw [first_zero h];exact first_nn s _ _
    · intro i p free miss'
      have q : ¬r a i := by simpa [above] using miss'
      have o : a ≠ i := by rintro rfl;contradiction
      have l := ih _ (erase_ssubset p) a i (by simp [fa]) (notMem_erase _ _) o
        (by rwa [insert_erase p]) ((free.erase _).insert q)
      rwa [insert_erase p] at l
    · intro i p _ _
      apply ih _ (erase_ssubset p) a b (by simp [fa]) (by simp [fb]) ne
      · exact la.mono (insert_subset_insert _ (erase_subset _ _))
      · exact lb.mono (insert_subset_insert _ (erase_subset _ _))
theorem first_down (s : Strict r) (i : ℕ) (p : i ∈ S) (fb : y ∉ S)
    (d : Free r S y) : first r (insert y S) i ≤ first r S i := by
  by_cases h : Free r (insert y S) i
  · have g := h.mono (subset_insert y S)
    have v := show i ∈ insert y S from mem_insert_of_mem p
    have o : i ≠ y := by rintro rfl;contradiction
    rw [first_opp s v h,first_opp s p g,erase_insert_of_ne o.symm]
    apply (inv_le_inv₀ (gain_pos s _ _) (gain_pos s _ _)).mpr
    apply gain_up s _ _ _ (notMem_erase _ _) (by simp [fb]) o
    · exact h.mono (insert_subset_insert _ (erase_subset _ _))
    · rw [insert_erase p];exact d
  · rw [first_zero h];exact first_nn s _ _
end Pivot
end
end

section
noncomputable section
namespace Pivot
open Finset Balance
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
def startAt (hit : ℕ → Bool) (w : Seq) : ℚ := (w.findIdx hit : ℚ)+1
def score (r : Rel) (S : Points) (f : Seq → ℚ) : ℚ :=
  (∑ w ∈ laws r S, f w)/mass r S
def reach (r : Rel) (hit : ℕ → Bool) (S : Points) := score r S (startAt hit)
theorem score_mul (s : Strict r) (S : Points) (f : Seq → ℚ) :
    score r S f * mass r S = ∑ w ∈ laws r S, f w := by
  rw [score,div_mul_cancel₀ _ (mass_pos s _).ne']
theorem score_nn (s : Strict r) {f : Seq → ℚ} (h : ∀ w ∈ laws r S, 0 ≤ f w) :
    0 ≤ score r S f := div_nonneg (sum_nonneg h) (mass_pos s _).le
theorem reach_nn (s : Strict r) (hit : ℕ → Bool) (S : Points) : 0 ≤ reach r hit S :=
  score_nn s (fun _ _ => by unfold startAt;positivity)
theorem hit_walk (s : Strict r) (hit : ℕ → Bool) (S : Points) :
    Walker r hit (reach r hit) S := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S; simp [Walker,reach,score,nil_law,startAt]
  have z (x : ℕ) :
      ∑ w ∈ laws r (S.erase x), startAt hit (x::w) =
      mass r (S.erase x) + mass r (S.erase x)*step hit (reach r hit) S x := by
    rw [step]
    by_cases o : hit x = true
    · simp [startAt,List.findIdx_cons,o,mass]
    have k (w : Seq) : startAt hit (x::w) = 1 + startAt hit w := by
      simp [startAt,List.findIdx_cons,o,add_comm]
    simp only [k,if_neg o,reach]
    rw [sum_add_distrib,mul_comm,score_mul s]
    simp [mass]
  rw [Walker,sum_choices]
  change ((∑ w ∈ laws r S, startAt hit w)/mass r S) = _
  rw [by_first s h]
  simp only [z,sum_add_distrib]
  rw [← count_first s h,add_div,div_self (mass_pos s _).ne']
theorem reach_up (s : Strict r) {hit : ℕ → Bool} (fb : y ∉ S)
    (d : Free r S y) (miss : hit y = false) :
    reach r hit S ≤ reach r hit (insert y S) := by
  induction S using Finset.strongInductionOn generalizing y with
  | _ S ih =>
    apply walk s fb miss (reach_nn s _ _) (hit_walk s _ _) (hit_walk s _ _)
      (fun i p => first_down s i p fb d)
    · intro i p q g
      have u := ih _ (erase_ssubset p) (notMem_erase i S) (q.erase i) g
      rwa [insert_erase p] at u
    · intro i p _ _
      exact ih _ (erase_ssubset p) (by simp [fb]) (d.erase _) miss
structure Upper (r : Rel) (S U : Points) : Prop where
  sub : U ⊆ S
  closed : ∀ i ∈ U, ∀ j ∈ S, r i j → j ∈ U
theorem pick (s : Strict r) (h : S.Nonempty) : ∃ a ∈ S, Free r S a := by
  obtain ⟨w,z⟩ := Balance.exists_ext s S.nodup_toList
  have g := (strong s).mpr z
  cases w with
  | nil => exact False.elim (nonempty_word h g rfl)
  | cons a w =>
    have u := (start s).mp g
    exact ⟨a,u.1,u.2.1⟩
theorem separated (s : Strict r) (a : Upper r S U) (diff : S ≠ U) :
    ∃ b ∈ S, b ∉ U ∧ Free r S b := by
  have g : (S \ U).Nonempty := by
    by_contra v
    exact diff (Subset.antisymm (by
      intro i e
      by_contra m
      exact v ⟨i,mem_sdiff.mpr ⟨e,m⟩⟩) a.sub)
  obtain ⟨b,h,k⟩ := pick s g
  obtain ⟨p,q⟩ := mem_sdiff.mp h
  refine ⟨b,p,q,?_⟩
  intro i e u
  by_cases z : i ∈ U
  · exact q (a.closed i z b p u)
  · exact k i (mem_sdiff.mpr ⟨e,z⟩) u
theorem Upper.erase (a : Upper r S U) (e : x ∉ U) : Upper r (S.erase x) U := by
  refine ⟨?_,fun i h j z => a.closed i h j (mem_erase.mp z).2⟩
  intro i h
  exact mem_erase.mpr ⟨by rintro rfl;contradiction,a.sub h⟩
theorem grow {f : Points → ℚ} (s : Strict r) (a : Upper r S U)
    (rise : ∀ b ∈ S, b ∉ U → ∀ V, U ⊆ V → V ⊆ S → b ∉ V → Free r V b →
      f V ≤ f (insert b V)) : f U ≤ f S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S=U
    · exact e.symm ▸ le_rfl
    obtain ⟨i,h,k,z⟩ := separated s a e
    have d := rise i h k _ (a.erase k).sub (erase_subset _ _) (notMem_erase _ _) (z.erase _)
    rw [insert_erase h] at d
    refine le_trans (ih _ (erase_ssubset h) (a.erase k) ?_) d
    intro b m g V v c
    exact rise b (mem_erase.mp m).2 g V v (Subset.trans c (erase_subset _ _))
theorem reach_mono (s : Strict r) (a : Upper r S U) {hit : ℕ → Bool}
    (keep : ∀ i ∈ S, hit i = true → i ∈ U) : reach r hit U ≤ reach r hit S := by
  apply grow s a
  intro b g p _ _ _ l m
  exact reach_up s l m (Bool.eq_false_iff.mpr (fun z => p (keep b g z)))
end Pivot
end
end

section
noncomputable section
namespace Pivot
open Finset Balance
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
def dual (r : Rel) : Rel := fun i j => r j i
theorem turn (s : Strict r) : Strict (dual r) :=
  ⟨s.irrefl,fun a b => s.trans b a⟩
theorem rev_mem : w.reverse ∈ laws (dual r) S ↔ w ∈ laws r S := by
  rw [legal,legal,List.pairwise_reverse]
  exact and_congr ⟨fun h => (List.reverse_perm _).symm.trans h,
    fun h => (List.reverse_perm _).trans h⟩ Iff.rfl
theorem turn_sum (r : Rel) (S : Points) (f : Seq → ℚ) :
    (∑ w ∈ laws r S, f w.reverse) = ∑ w ∈ laws (dual r) S, f w := by
  refine sum_bij (fun w _ => w.reverse) (fun _ m => rev_mem.mpr m) ?_ ?_ (by intros; rfl)
  · intro w _ u _ h
    simpa using congrArg List.reverse h
  · intro w h
    exact ⟨w.reverse,rev_mem.mp (by simpa using h),List.reverse_reverse _⟩
@[simp] theorem turn_mass (r : Rel) (S : Points) : mass (dual r) S = mass r S := by
  simpa [mass] using (turn_sum r S (fun _ => 1)).symm
theorem gain_mono (s : Strict r) (a : Upper r S U) (fb : y ∉ S)
    (lb : Free r S y) (miss : ∀ i ∈ S, i ∉ U → ¬r y i) : gain r y U ≤ gain r y S := by
  apply grow s a
  intro b g p V _ c f m
  have ne : y ≠ b := by rintro rfl;contradiction
  exact gain_up s V y b (fun q => fb (c q)) f ne
    ((lb.mono c).insert (lb b g)) (m.insert (miss b g p))
theorem Upper.drop (a : Upper r S U) (f : Free r U x) : Upper r S (U.erase x) := by
  refine ⟨Subset.trans (erase_subset _ _) a.sub,?_⟩
  intro i h j z l
  have u := (mem_erase.mp h).2
  exact mem_erase.mpr ⟨by rintro rfl;exact f i u l,a.closed i u j z l⟩
theorem Upper.shrink (a : Upper r S U) (l : U ⊆ T) (h : T ⊆ S) : Upper r T U :=
  ⟨l,fun i f j e => a.closed i f j (h e)⟩
theorem Upper.union (a : Upper r S U) (c : Upper r S T) : Upper r S (U ∪ T) := by
  refine ⟨union_subset a.sub c.sub,?_⟩
  intro i h j d l
  rw [mem_union]
  exact (mem_union.mp h).imp (fun u => a.closed i u j d l) (fun u => c.closed i u j d l)
theorem Upper.inter (a : Upper r S U) (c : Upper r S T) : Upper r S (U ∩ T) := by
  refine ⟨Subset.trans inter_subset_left a.sub,?_⟩
  intro i h j d l
  exact mem_inter.mpr ⟨a.closed i (mem_inter.mp h).1 j d l,c.closed i (mem_inter.mp h).2 j d l⟩
theorem fishburn (s : Strict r) (a : Upper r S U) (c : Upper r S T) :
    mass r U * mass r T ≤ mass r (U ∩ T) * mass r (U ∪ T) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U ⊆ T
    · rw [inter_eq_left.mpr h,union_eq_right.mpr h]
    have m := (a.inter c).shrink inter_subset_left a.sub
    obtain ⟨b,k,e,g⟩ := separated s m (by
      intro q
      exact h (inter_eq_left.mp q.symm))
    have l : b ∉ T := fun w => e (mem_inter.mpr ⟨k,w⟩)
    have z := a.drop g
    have d := ih _ (erase_ssubset k) z
    have eq : U.erase b ∩ T = U ∩ T := by
      ext i
      simp only [mem_inter,mem_erase]
      by_cases p : i=b <;> simp [p,l]
    rw [eq] at d
    have t : Free r (U.erase b ∪ T) b := by
      intro i v u
      rcases mem_union.mp v with x|x
      · exact g i (mem_erase.mp x).2 u
      · exact l (c.closed i x _ (a.sub k) u)
    have p : b ∉ U.erase b ∪ T := by simp [l]
    have f := gain_mono s (z.shrink subset_union_left (z.union c).sub) p t
      (by
        intro i j w u
        exact w (mem_erase.mpr ⟨by rintro rfl;contradiction,
          a.closed b k i ((z.union c).sub j) u⟩))
    rw [gain,gain,← insert_union,insert_erase k,div_le_div_iff₀ (mass_pos s _) (mass_pos s _)] at f
    apply le_of_mul_le_mul_left _ (mass_pos s (U.erase b))
    linarith only [mul_le_mul_of_nonneg_right f (mass_pos s (U ∩ T)).le,
      mul_le_mul_of_nonneg_left d (mass_pos s U).le]
abbrev Lower (r : Rel) (S U : Points) := Upper (dual r) S U
theorem fishburn_lower (s : Strict r) (a : Lower r S U) (c : Lower r S T) :
    mass r U * mass r T ≤ mass r (U ∩ T) * mass r (U ∪ T) := by
  simpa using fishburn (turn s) a c
end Pivot
end
end

section
noncomputable section
namespace Pivot
open Finset Balance
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
open scoped FinsetFamily
def Closed (D : Finset Points) :=
  ∀ i ∈ D, ∀ j ∈ D, i ∩ j ∈ D ∧ i ∪ j ∈ D
def restrict (D : Finset Points) (f : Points → ℚ) (i : Points) :=
  if i ∈ D then f i else 0
def NN (D : Finset Points) (f : Points → ℚ) := ∀ i ∈ D, 0 ≤ f i
variable {D : Finset Points} {f g h k μ : Points → ℚ}
theorem NN.rest (u : NN D f) : 0 ≤ restrict D f := by
  intro i
  change 0 ≤ restrict D f i
  unfold restrict
  split
  · exact u i ‹_›
  · exact le_rfl
theorem NN.mul (u : NN D f) (v : NN D g) : NN D (fun i => f i*g i) :=
  fun i e => mul_nonneg (u i e) (v i e)
theorem restrict_sum (D : Finset Points) (f : Points → ℚ) :
    (∑ i ∈ D, restrict D f i) = ∑ i ∈ D, f i :=
  sum_congr rfl (fun _ m => by simp [restrict,m])
theorem four (c : Closed D) (u : NN D f) (v : NN D g) (w : NN D h) (z : NN D k)
    (b : ∀ i ∈ D, ∀ j ∈ D, f i*g j ≤ h (i ∩ j)*k (i ∪ j)) :
    (∑ i ∈ D, f i) * (∑ i ∈ D, g i) ≤ (∑ i ∈ D, h i) * (∑ i ∈ D, k i) := by
  have int : D ⊼ D = D := by
    ext x;rw [mem_infs]
    exact ⟨by rintro ⟨i,p,j,q,rfl⟩;exact (c i p j q).1,
      fun p => ⟨x,p,x,p,inf_idem _⟩⟩
  have un : D ⊻ D = D := by
    ext x;rw [mem_sups]
    exact ⟨by rintro ⟨i,p,j,q,rfl⟩;exact (c i p j q).2,
      fun p => ⟨x,p,x,p,sup_idem _⟩⟩
  have e : ∀ i j, restrict D f i * restrict D g j ≤
      restrict D h (i ∩ j) * restrict D k (i ∪ j) := by
    intro i j
    have l := mul_nonneg (w.rest (i ∩ j)) (z.rest (i ∪ j))
    by_cases p : i ∈ D
    · by_cases q : j ∈ D
      · simpa only [restrict,p,q,(c i p j q).1,(c i p j q).2,ite_true] using b i p j q
      · rw [show restrict D g j = 0 by simp [restrict,q],mul_zero];exact l
    · rw [show restrict D f i = 0 by simp [restrict,p],zero_mul];exact l
  have a := four_functions_theorem _ _ _ _ u.rest v.rest w.rest z.rest e D D
  simpa only [int,un,restrict_sum] using a
def LogSuper (D : Finset Points) (μ : Points → ℚ) :=
  ∀ i ∈ D, ∀ j ∈ D, μ i*μ j ≤ μ (i ∩ j)*μ (i ∪ j)
def Weighted (D : Finset Points) (μ f : Points → ℚ) := ∑ i ∈ D, μ i*f i
theorem anticorrelation (c : Closed D) (u : NN D μ) (v : NN D f) (w : NN D g)
    (b : LogSuper D μ)
    (inc : ∀ i ∈ D, ∀ j ∈ D, i ⊆ j → f i ≤ f j)
    (dec : ∀ i ∈ D, ∀ j ∈ D, i ⊆ j → g j ≤ g i) :
    Weighted D μ (fun i => f i*g i) * (∑ i ∈ D, μ i) ≤
      Weighted D μ g * Weighted D μ f := by
  apply four c (u.mul (v.mul w)) u (u.mul w) (u.mul v)
  intro i a j p
  have h := c i a j p
  have e := mul_le_mul (inc _ a _ h.2 subset_union_left) (dec _ h.1 _ a inter_subset_left)
    (w i a) (v _ h.2)
  have k := mul_le_mul (b i a j p) e (mul_nonneg (v i a) (w i a))
    (mul_nonneg (u _ h.1) (u _ h.2))
  linarith only [k]
end Pivot
end
end

section
noncomputable section
namespace Pivot
open Finset Balance
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
structure Cut (r : Rel) (S : Points) (x : ℕ) (I : Points) : Prop where
  ideal : Lower r S I
  avoids : x ∉ I
  before : ∀ i ∈ S, r i x → i ∈ I
def back (S : Points) (x : ℕ) (I : Points) := S.erase x \ I
variable {I J : Points}
theorem mem_back : y ∈ back S x I ↔ y ≠ x ∧ y ∈ S ∧ y ∉ I := by
  simp only [back,mem_sdiff,mem_erase,and_assoc]
theorem Cut.upper (c : Cut r S x I) : Upper r S (back S x I) := by
  refine ⟨Subset.trans sdiff_subset (erase_subset _ _),?_⟩
  intro i h j m l
  obtain ⟨_,u,f⟩ := mem_back.mp h
  exact mem_back.mpr ⟨by rintro rfl;exact f (c.before i u l),m,
    fun k => f (c.ideal.closed j k i u l)⟩
theorem Cut.inter (a : Cut r S x I) (b : Cut r S x J) : Cut r S x (I ∩ J) :=
  ⟨a.ideal.inter b.ideal,fun z => a.avoids (mem_inter.mp z).1,
    fun i m l => mem_inter.mpr ⟨a.before i m l,b.before i m l⟩⟩
theorem Cut.union (a : Cut r S x I) (b : Cut r S x J) : Cut r S x (I ∪ J) :=
  ⟨a.ideal.union b.ideal,by simp [a.avoids,b.avoids],
    fun i m l => mem_union.mpr (.inl (a.before i m l))⟩
def weight (r : Rel) (S : Points) (x : ℕ) (I : Points) := mass r I * mass r (back S x I)
theorem weight_pos (s : Strict r) (S : Points) (x : ℕ) (I : Points) :
    0 < weight r S x I := mul_pos (mass_pos s _) (mass_pos s _)
theorem weight_super (s : Strict r) (a : Cut r S x I) (b : Cut r S x J) :
    weight r S x I * weight r S x J ≤ weight r S x (I ∩ J) * weight r S x (I ∪ J) := by
  have h := mul_le_mul (fishburn_lower s a.ideal b.ideal) (fishburn s a.upper b.upper)
    (mul_pos (mass_pos s _) (mass_pos s _)).le (mul_pos (mass_pos s _) (mass_pos s _)).le
  have p : back S x (I ∩ J) = back S x I ∪ back S x J :=
    sdiff_inter_distrib_right _ _ _
  have g : back S x (I ∪ J) = back S x I ∩ back S x J := sdiff_union_distrib _ _ _
  unfold weight
  rw [p,g]
  linarith only [h]
def priorTo (x : ℕ) (w : Seq) : Seq := w.take (w.idxOf x)
def later (x : ℕ) (w : Seq) : Seq := w.drop (w.idxOf x + 1)
def earlier (x : ℕ) (w : Seq) : Points := (priorTo x w).toFinset
theorem around (m : x ∈ w) : priorTo x w ++ x :: later x w = w := by
  have e := List.take_append_drop (w.idxOf x) w
  rw [List.drop_eq_getElem_cons (List.idxOf_lt_length_of_mem m),List.getElem_idxOf] at e
  exact e
theorem sides (z : x ∉ w) (v : Seq) :
    priorTo x (w++x::v) = w ∧ later x (w++x::v) = v := by
  have t : (w++x::v).idxOf x = w.length := by simp [List.idxOf_append_of_notMem z]
  simp only [priorTo,later,t,List.take_left]
  rw [← List.drop_drop,List.drop_left]
  exact ⟨trivial,rfl⟩
theorem earlier_before (h : w ∈ laws r S) (m : y ∈ S) :
    y ∈ earlier x w ↔ w.idxOf y < w.idxOf x := by
  rw [earlier,List.mem_toFinset,priorTo,Slots.in_take (nd h) ((inside h).mpr m)]
theorem prior_cut (s : Strict r) (h : w ∈ laws r S) (p : x ∈ S) :
    Cut r S x (earlier x w) := by
  have g : earlier x w ⊆ S := by
    intro i m
    exact (inside h).mp (List.take_subset _ _ (List.mem_toFinset.mp m))
  have top := ((strong s).mp h).2
  refine ⟨⟨g,?_⟩,by simp [earlier_before h p],?_⟩
  · intro i e j m a
    have q := (earlier_before h (g e)).mp e
    exact (earlier_before h m).mpr (Nat.lt_trans
      (top _ ((inside h).mpr m) _ ((inside h).mpr (g e)) a) q)
  · intro i e a
    exact (earlier_before h e).mpr (top _ ((inside h).mpr e) _ ((inside h).mpr p) a)
end Pivot
end
end

section
noncomputable section
namespace Pivot
open Finset Balance
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
variable {I J : Points}
theorem glue (_s : Strict r) (c : Cut r S x I) (p : x ∈ S) (a : w ∈ laws r I)
    (b : v ∈ laws r (back S x I)) : w ++ x::v ∈ laws r S := by
  have side (i : ℕ) : i ∈ x::v ↔ i ∈ S ∧ i ∉ I := by
    rw [List.mem_cons,inside b,mem_back]
    by_cases h : i = x
    · simp [h,p,c.avoids]
    · simp [h]
  rw [form,List.nodup_append,List.nodup_cons,List.pairwise_append,List.pairwise_cons]
  refine ⟨⟨nd a,⟨by simp [inside b,mem_back],nd b⟩,?_⟩,?_,(legal.mp a).2,
    ⟨?_,(legal.mp b).2⟩,?_⟩
  · intro i hi j hj e
    subst j
    exact ((side i).mp hj).2 ((inside a).mp hi)
  · intro i
    rw [List.mem_append,inside a,side]
    exact ⟨fun h => h.elim (fun v => c.ideal.sub v) And.left,
      fun h => or_iff_not_imp_left.mpr (fun k => ⟨h,k⟩)⟩
  · intro i m f
    obtain ⟨_,q,o⟩ := mem_back.mp ((inside b).mp m)
    exact o (c.before i q f)
  · intro i k j m f
    obtain ⟨y,o⟩ := (side j).mp m
    exact o (c.ideal.closed i ((inside a).mp k) j y f)
theorem separate (p : x ∈ S) (h : w ∈ laws r S) (e : earlier x w = I) :
    priorTo x w ∈ laws r I ∧ later x w ∈ laws r (back S x I) := by
  have z := around ((inside h).mpr p)
  have f : ∀ i, i ∈ priorTo x w ↔ i ∈ I := by
    intro i
    rw [← e,earlier,List.mem_toFinset]
  have g : priorTo x w ++ x :: later x w ∈ laws r S := by rwa [z]
  rw [form,List.nodup_append,List.nodup_cons,List.pairwise_append,List.pairwise_cons] at g
  refine ⟨form.mpr ⟨g.1.1,f,g.2.2.1⟩,
    form.mpr ⟨g.1.2.1.2,?_,g.2.2.2.1.2⟩⟩
  intro i
  rw [mem_back,← f,← g.2.1,List.mem_append,List.mem_cons]
  constructor
  · intro m
    exact ⟨by rintro rfl;exact g.1.2.1.1 m,.inr (.inr m),
      fun y => g.1.2.2 _ y _ (List.mem_cons_of_mem _ m) rfl⟩
  · rintro ⟨q,y,k⟩
    exact (y.resolve_left k).resolve_left q
def part (r : Rel) (S : Points) (x : ℕ) (I : Points) :=
  (laws r S).filter (fun w => earlier x w = I)
theorem split_sum (s : Strict r) (p : x ∈ S) (a : Cut r S x I) (f : Seq → Seq → ℚ) :
    (∑ w ∈ part r S x I, f (priorTo x w) (later x w)) =
      ∑ u ∈ laws r I, ∑ v ∈ laws r (back S x I), f u v := by
  let F : Seq × Seq → ℚ := fun t => f t.1 t.2
  rw [← sum_product _ _ F]
  symm
  have g (t : Seq × Seq) (m : t ∈ laws r I ×ˢ laws r (back S x I)) :
      priorTo x (t.1++x::t.2) = t.1 ∧ later x (t.1++x::t.2) = t.2 :=
    sides (fun b => a.avoids ((inside (mem_product.mp m).1).mp b)) _
  apply sum_bij (fun t _ => t.1++x::t.2)
  · intro t h
    obtain ⟨u,v⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨glue s a p u v,?_⟩
    rw [earlier,(g _ h).1]
    ext i
    rw [List.mem_toFinset,inside u]
  · intro t h t' h' e
    apply Prod.ext
    · rw [← (g _ h).1,← (g _ h').1,e]
    · rw [← (g _ h).2,← (g _ h').2,e]
  · intro w z
    obtain ⟨h,e⟩ := mem_filter.mp z
    exact ⟨(priorTo x w,later x w),mem_product.mpr (separate p h e),
      around ((inside h).mpr p)⟩
  · intro t h
    rw [(g _ h).1,(g _ h).2]
theorem independence (s : Strict r) (p : x ∈ S) (a : Cut r S x I) (f g : Seq → ℚ) :
    (∑ w ∈ part r S x I, f (priorTo x w) * g (later x w)) =
      weight r S x I * (score r I f * score r (back S x I) g) := by
  rw [split_sum s p a (fun u v => f u * g v)]
  simp only [← mul_sum]
  rw [← sum_mul,← score_mul s,← score_mul s,weight]
  ring
end Pivot
end
end

section
noncomputable section
namespace Pivot
open Finset Balance
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
variable {I J : Points} {D : Finset Points}
structure Window (r : Rel) (S : Points) (x : ℕ) (D : Finset Points) : Prop where
  cuts : ∀ i ∈ D, Cut r S x i
  closed : Closed D
def restrictWords (r : Rel) (S : Points) (x : ℕ) (D : Finset Points) :=
  (laws r S).filter (fun w => earlier x w ∈ D)
theorem filtered : w ∈ restrictWords r S x D ↔ w ∈ laws r S ∧ earlier x w ∈ D :=
  mem_filter
theorem blocks (r : Rel) (S : Points) (x : ℕ) (D : Finset Points) (f : Seq → ℚ) :
    (∑ w ∈ restrictWords r S x D, f w) = ∑ i ∈ D, ∑ w ∈ part r S x i, f w := by
  have g : ∀ w ∈ restrictWords r S x D, earlier x w ∈ D :=
    fun w h => (filtered.mp h).2
  rw [← sum_fiberwise_of_maps_to g]
  apply sum_congr rfl
  intro i h
  apply sum_congr _ (by intros;rfl)
  ext w
  simp only [part,mem_filter,filtered]
  by_cases a : earlier x w = i <;> simp [a,h]
theorem over_window (s : Strict r) (p : x ∈ S) (z : Window r S x D) (f g : Seq → ℚ) :
    (∑ w ∈ restrictWords r S x D, f (priorTo x w) * g (later x w)) =
      Weighted D (weight r S x) (fun I => score r I f * score r (back S x I) g) := by
  rw [blocks]
  exact sum_congr rfl (fun i a => independence s p (z.cuts i a) _ _)
@[simp] theorem score_one (s : Strict r) (U : Points) : score r U (fun _ => 1) = 1 := by
  simpa [score, ← show (#(laws r U):ℚ) = mass r U from rfl, mass] using
    (div_self (mass_pos s U).ne')
def Up (r : Rel) (D : Finset Points) (f : Seq → ℚ) :=
  ∀ i ∈ D, ∀ j ∈ D, i ⊆ j → score r i f ≤ score r j f
def Down (r : Rel) (S : Points) (x : ℕ) (D : Finset Points) (g : Seq → ℚ) :=
  ∀ i ∈ D, ∀ j ∈ D, i ⊆ j → score r (back S x j) g ≤ score r (back S x i) g
theorem product_law (s : Strict r) (p : x ∈ S) (z : Window r S x D) (f g : Seq → ℚ)
    (fnn : ∀ w, 0 ≤ f w) (gnn : ∀ w, 0 ≤ g w) (u : Up r D f) (v : Down r S x D g) :
    (∑ w ∈ restrictWords r S x D, f (priorTo x w) * g (later x w)) *
      (#(restrictWords r S x D):ℚ) ≤
      (∑ w ∈ restrictWords r S x D, g (later x w)) *
      (∑ w ∈ restrictWords r S x D, f (priorTo x w)) := by
  have g₁ := over_window s p z f (fun _ => 1)
  have g₂ := over_window s p z (fun _ => 1) g
  have e := over_window s p z (fun _ => 1) (fun _ => 1)
  simp only [score_one s,mul_one,one_mul] at g₁ g₂ e
  simp only [sum_const,nsmul_eq_mul,mul_one,Weighted] at e
  rw [over_window s p z f g,g₁,g₂,e]
  exact anticorrelation z.closed (fun i _ => (weight_pos s S x i).le)
    (fun _ _ => score_nn s (fun w _ => fnn w)) (fun _ _ => score_nn s (fun w _ => gnn w))
    (fun i a j b => weight_super s (z.cuts i a) (z.cuts j b)) u v
def Guard (S : Points) (I : Points) (req ban : ℕ → Bool) :=
  (∀ i ∈ S, req i = true → i ∈ I) ∧ (∀ i ∈ I, ban i = false)
open scoped Classical in
def family (r : Rel) (S : Points) (x : ℕ) (req ban : ℕ → Bool) :=
  S.powerset.filter (fun I => Cut r S x I ∧ Guard S I req ban)
variable {req ban : ℕ → Bool}
theorem mem_family : I ∈ family r S x req ban ↔ Cut r S x I ∧ Guard S I req ban := by
  classical
  rw [family,mem_filter,mem_powerset]
  exact ⟨And.right,fun a => ⟨a.1.ideal.sub,a⟩⟩
theorem guarded (r : Rel) (S : Points) (x : ℕ) (req ban : ℕ → Bool) :
    Window r S x (family r S x req ban) := by
  refine ⟨fun _ a => (mem_family.mp a).1,?_⟩
  intro i m j k
  obtain ⟨a,h,l⟩ := mem_family.mp m
  obtain ⟨b,t,g⟩ := mem_family.mp k
  exact ⟨mem_family.mpr ⟨a.inter b,fun v q f => mem_inter.mpr ⟨h v q f,t v q f⟩,
    fun v u => l v (mem_inter.mp u).1⟩,
    mem_family.mpr ⟨a.union b,fun v q f => mem_union.mpr (.inl (h v q f)),
    fun v u => (mem_union.mp u).elim (l v) (g v)⟩⟩
theorem occasion (s : Strict r) (p : x ∈ S) :
    w ∈ restrictWords r S x (family r S x req ban) ↔
      w ∈ laws r S ∧ Guard S (earlier x w) req ban := by
  rw [filtered,mem_family]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,prior_cut s h.1 p,h.2⟩⟩
end Pivot
end
end

section
noncomputable section
namespace Pivot
open Finset Balance
variable {r : Rel} {S T U : Points} {x y : ℕ} {w v : Seq}
variable {I J : Points} {D : Finset Points} {req ban target : ℕ → Bool}
def endsAt (req : ℕ → Bool) (w : Seq) : ℚ := startAt req w.reverse
theorem rev_mean (r : Rel) (req : ℕ → Bool) (I : Points) :
    score r I (endsAt req) = reach (dual r) req I := by
  unfold score endsAt reach
  rw [turn_sum,score,turn_mass]
theorem startAt_nn (req : ℕ → Bool) (w : Seq) : 0 ≤ startAt req w :=
  by unfold startAt;positivity
theorem ends_up (s : Strict r) :
    Up r (family r S x req ban) (endsAt req) := by
  intro i m j k v
  obtain ⟨a,h,_⟩ := mem_family.mp m
  have d := (mem_family.mp k).1
  rw [rev_mean,rev_mean]
  exact reach_mono (turn s) (a.ideal.shrink v d.ideal.sub)
    (fun p u => h p (d.ideal.sub u))
theorem start_down (s : Strict r) (z : Window r S x D)
    (av : ∀ i ∈ D, ∀ k ∈ i, target k = false) : Down r S x D (startAt target) := by
  intro i m j k v
  have l : back S x j ⊆ back S x i := sdiff_subset_sdiff (Subset.refl _) v
  apply reach_mono s ((z.cuts j k).upper.shrink l (z.cuts i m).upper.sub)
  intro a t h
  obtain ⟨b,_,_⟩ := mem_back.mp t
  exact mem_back.mpr ⟨b,(z.cuts i m).upper.sub t,fun g =>
    Bool.noConfusion (h.symm.trans (av _ k _ g))⟩
abbrev slice (r : Rel) (S : Points) (x : ℕ) (req ban : ℕ → Bool) :=
  restrictWords r S x (family r S x req ban)
theorem first_law (s : Strict r) (p : x ∈ S) (req ban : ℕ → Bool) :
    (∑ w ∈ slice r S x req ban, endsAt req (priorTo x w) * startAt ban (later x w)) *
      (#(slice r S x req ban):ℚ) ≤
      (∑ w ∈ slice r S x req ban, startAt ban (later x w)) *
      (∑ w ∈ slice r S x req ban, endsAt req (priorTo x w)) := by
  exact product_law s p (guarded r S x req ban) _ _
    (fun w => startAt_nn _ _) (startAt_nn _) (ends_up s)
    (start_down s (guarded r S x req ban) (fun _ m => (mem_family.mp m).2.2))
open scoped Classical in
def ready (S : Points) (req : ℕ → Bool) (u : Seq) : ℚ :=
  if ∀ i ∈ S, req i = true → i ∈ u then 1 else 0
theorem ready_nn (S : Points) (req : ℕ → Bool) (u : Seq) : 0 ≤ ready S req u := by
  unfold ready;split <;> norm_num
open scoped Classical in
theorem ready_mean (s : Strict r) (I S : Points) (req : ℕ → Bool) :
    score r I (ready S req) = if ∀ i ∈ S, req i = true → i ∈ I then 1 else 0 := by
  have h (w) (m : w ∈ laws r I) :
      ready S req w = if ∀ i ∈ S, req i = true → i ∈ I then 1 else 0 := by
    simp only [ready,inside m]
  rw [score,sum_congr rfl h,sum_const,nsmul_eq_mul]
  change mass r I * _ / mass r I = _
  rw [mul_comm,mul_div_cancel_right₀ _ (mass_pos s _).ne']
theorem ready_up (s : Strict r) (S : Points) (D : Finset Points) (req : ℕ → Bool) :
    Up r D (ready S req) := by
  intro i _ j _ v
  rw [ready_mean s,ready_mean s]
  split
  · next h =>
    rw [if_pos (fun k a b => v (h k a b))]
  · split <;> norm_num
def emptyHit : ℕ → Bool := fun _ => false
def single (y : ℕ) : ℕ → Bool := fun i => decide (i = y)
theorem second_law (s : Strict r) (p : x ∈ S) (v : y ∈ S) (req : ℕ → Bool)
    (av : ∀ i ∈ S, target i = true → r y i) :
    (∑ w ∈ slice r S x emptyHit (single y), ready S req (priorTo x w) * startAt target (later x w))
      * (#(slice r S x emptyHit (single y)):ℚ) ≤
      (∑ w ∈ slice r S x emptyHit (single y), startAt target (later x w)) *
      (∑ w ∈ slice r S x emptyHit (single y), ready S req (priorTo x w)) := by
  apply product_law s p (guarded r S x emptyHit (single y)) _ _
    (ready_nn _ _) (startAt_nn _) (ready_up s _ _ _)
  apply start_down s (guarded _ _ _ _ _)
  intro i h k t
  obtain ⟨a,_,b⟩ := mem_family.mp h
  apply Bool.eq_false_iff.mpr
  intro e
  have z := b y (a.ideal.closed k t y v (av k (a.ideal.sub t) e))
  simp [single] at z
end Pivot
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
def edge (d : Word) (x y : ℕ) := down d y x = true
def points (d : Word) : Points := Finset.range d.length
abbrev full (d : Word) := laws (edge d) (points d)
abbrev base (d : Word) (y : ℕ) := laws (edge d) ((points d).erase y)
@[simp] theorem mem_points : x ∈ points d ↔ x < d.length := mem_range
theorem strict (t : Topological d) : Strict (edge d) := by
  constructor
  · intro a h;exact Nat.lt_irrefl _ (down_small t h).2
  · intro a b c h k
    have u := (down_small t h).1
    have v := (down_small t k).1
    unfold edge at *
    rw [down_get d u] at h
    rw [down_get d v] at k ⊢
    exact t.transitive _ u _ v k _ h
theorem top (t : Topological d) :
    w ∈ laws (edge d) (points d) ↔ w ∈ orders d := by
  have pm : (points d).toList.Perm (List.range d.length) := by
    rw [List.perm_ext_iff_of_nodup (nodup_toList _) List.nodup_range]
    simp
  rw [strong (strict t),Balance.Ext,mem_orders]
  constructor
  · rintro ⟨p,h⟩
    have z := p.trans pm
    refine ⟨z,?_⟩
    intro i a j b
    have q := goes_back t b
    exact h _ (z.symm.subset (List.mem_range.mpr (Nat.lt_trans q a))) _
      (z.symm.subset (List.mem_range.mpr a)) (by rwa [edge,down_get d a])
  · rintro ⟨p,h⟩
    refine ⟨p.trans pm.symm,?_⟩
    intro i _ j _ a
    have g := (down_small t a).1
    exact h j g i (by rwa [edge,down_get d g] at a)
theorem as_set (t : Topological d) : full d = (orders d).toFinset := by
  ext w
  exact (top t).trans List.mem_toFinset.symm
theorem reduced (t : Topological d) (p : y < d.length) :
    e ∈ base d y ↔ Reduced d y e := by
  constructor
  · intro h
    have f : y ∉ e := by simp [inside h]
    constructor
    · rw [List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨f,nd h⟩) List.nodup_range]
      intro i
      rw [List.mem_cons,inside h,mem_erase,mem_points,List.mem_range]
      by_cases a : i=y <;> simp [a,p]
    · intro i a j b u g
      have m (i) (v : i < d.length) (k : i ≠ y) : i ∈ e :=
        (inside h).mpr (mem_erase.mpr ⟨k,mem_points.mpr v⟩)
      exact ((strong (strict t)).mp h).2 _ (m j (Nat.lt_trans (goes_back t b) a) g) _
        (m i a u) (by rwa [edge,down_get d a])
  · intro h
    have f (i) (m : i ∈ e) : i ≠ y ∧ i < d.length :=
      ⟨by rintro rfl;exact h.fresh m,List.mem_range.mp (h.pm.subset (List.mem_cons_of_mem _ m))⟩
    rw [strong (strict t)]
    constructor
    · rw [List.perm_ext_iff_of_nodup h.nd (nodup_toList _)]
      intro i
      rw [mem_toList,mem_erase,mem_points]
      exact ⟨f _,fun a => h.old a.2 a.1⟩
    · intro i a j b v
      exact h.respects j (f _ b).2 i (by rwa [edge,down_get d (f _ b).2] at v)
        (f _ b).1 (f _ a).1
theorem width_ok (t : Topological d) (u : Reduced d y e) : lo d y e ≤ hi d y e := by
  apply (last_le u.nd).mpr
  intro i m v
  by_cases a : hi d y e < e.length
  · have g : up d y e[hi d y e] = true := List.findIdx_getElem
    have q := (strict t).trans (show edge d i y from v) (show edge d y e[hi d y e] from g)
    have h := (down_small t g).1
    have z := u.respects _ h _ (by rwa [edge,down_get d h] at q)
      (Nat.ne_of_gt (down_small t g).2) (Nat.ne_of_lt (down_small t v).2)
    rwa [u.nd.idxOf_getElem] at z
  exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem m) (Nat.le_of_not_gt a)
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
def inc (p : Bool) : ℚ := if p then 1 else 0
@[simp] theorem inc_zero : inc false = 0 := rfl
@[simp] theorem inc_one : inc true = 1 := rfl
theorem of_total {l : List Word} (h : l.Nodup) (f : Word → Int) :
    (∑ w ∈ l.toFinset, (f w : ℚ)) = ((total l f):ℚ) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    obtain ⟨z,g⟩ := List.nodup_cons.mp h
    simp [Finset.sum_insert, z, ih g,total]
theorem of_count {l : List Word} (h : l.Nodup) (f : Word → Bool) :
    (∑ w ∈ l.toFinset, inc (f w)) = ((l.countP f):ℚ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨z,g⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,sum_insert (by simpa using z),List.countP_cons,ih g]
    cases f a <;> simp [add_comm]
theorem of_orders (t : Topological d) (f : Word → Int) :
    (∑ w ∈ full d, (f w : ℚ)) = ((total (orders d) f):ℚ) := by
  rw [as_set t,of_total (nodup_orders d)]
theorem of_events (t : Topological d) (f : Word → Bool) :
    (∑ w ∈ full d, inc (f w)) = (((orders d).countP f):ℚ) := by
  rw [as_set t,of_count (nodup_orders d)]
theorem size_eq (t : Topological d) : (#(full d):ℚ) = Estimate.size d := by
  rw [as_set t,List.toFinset_card_of_nodup (nodup_orders d)]
  simp [Estimate.size,Rank.N]
abbrev interval (d : Word) (y : ℕ) (e : Word) := Finset.Icc (lo d y e) (hi d y e)
abbrev batch (d : Word) (y : ℕ) (e : Word) := (full d).filter (fun w => w.erase y = e)
theorem legal_window : k ∈ interval d y e ↔ Slots.Window d y e k := mem_Icc
theorem over_one (t : Topological d) (p : y < d.length) (m : e ∈ base d y)
    (f : Word → ℚ) :
    (∑ w ∈ batch d y e, f w) = ∑ k ∈ interval d y e, f (e.insertIdx k y) := by
  have z := (reduced t p).mp m
  symm
  apply sum_bij (fun k _ => e.insertIdx k y)
  · intro k h
    exact mem_filter.mpr ⟨(top t).mpr (z.full t (legal_window.mp h)),
      (inserted z.fresh (legal_window.mp h).len).1⟩
  · intro i a j b g
    rw [← (inserted z.fresh (legal_window.mp a).len).2,
      ← (inserted z.fresh (legal_window.mp b).len).2,g]
  · intro w h
    obtain ⟨q,r⟩ := mem_filter.mp h
    subst e
    have a := (top t).mp q
    exact ⟨w.idxOf y,legal_window.mpr (erase_properties t a p).2,
      insert_erased (every_index a p)⟩
  · intros; rfl
theorem sum_batches (t : Topological d) (p : y < d.length) (f : Word → ℚ) :
    (∑ w ∈ full d, f w) = ∑ e ∈ base d y, ∑ w ∈ batch d y e, f w :=
  (sum_fiberwise_of_maps_to (g:=fun w : Word => w.erase y) (t:=base d y)
    (fun _ m => (reduced t p).mpr (erase_properties t ((top t).mp m) p).1) f).symm
theorem sum_slots (t : Topological d) (p : y < d.length) (f : Word → ℚ) :
    (∑ w ∈ full d, f w) =
      ∑ e ∈ base d y, ∑ k ∈ interval d y e, f (e.insertIdx k y) := by
  rw [sum_batches t p]
  exact sum_congr rfl (fun _ m => over_one t p m f)
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {p : ℕ → Bool}
theorem reaches (h : w.Nodup) (a : last p w = j+1) : ∃ i ∈ w, p i = true ∧ w.idxOf i = j := by
  by_contra v
  have b : last p w ≤ j := by
    apply (last_le h).mpr
    intro i m q
    have r := member_last h m q
    have u : w.idxOf i ≠ j := fun z => v ⟨i,m,q,z⟩
    omega
  omega
theorem no_tie (h : w.Nodup) (m : x ∈ w) (b : p x = false) :
    last p w ≠ w.idxOf x + 1 := by
  intro r
  obtain ⟨i,u,k,e⟩ := reaches h r
  have f : i ≠ x := by rintro rfl; simp_all only [Bool.false_eq_true]
  exact distinct_index u m f e
theorem pass (h : w.Nodup) (m : x ∈ w) (b : p x = false) :
    w.idxOf x < w.findIdx p ↔ ∀ i ∈ priorTo x w, p i = false := by
  have g : w.idxOf x+1 ≤ w.length := List.idxOf_lt_length_of_mem m
  rw [show (w.idxOf x < w.findIdx p) = (w.idxOf x+1 ≤ w.findIdx p) by rfl,le_first h g]
  constructor
  · intro l i a
    have t := List.take_subset _ _ a
    have r := (in_take h t).mp a
    exact Bool.eq_false_iff.mpr (fun z => Nat.not_lt_of_ge (Nat.le_of_succ_le (l i t z)) r)
  · intro l i t z
    have ne : i ≠ x := by rintro rfl; simp_all only [Bool.false_eq_true]
    have q := distinct_index t m ne
    have v : ¬w.idxOf i < w.idxOf x := fun a =>
      Bool.noConfusion (z.symm.trans (l i ((in_take h t).mpr a)))
    omega
theorem start_suffix (h : w.Nodup) (m : x ∈ w) (b : p x = false)
    (a : w.idxOf x < w.findIdx p) :
    startAt p (later x w) = (w.findIdx p:ℚ) - w.idxOf x := by
  have g := (pass h m b).mp a
  have e : (priorTo x w ++ x::later x w).findIdx p = w.findIdx p := by rw [around m]
  have v : (priorTo x w).length = w.idxOf x := by
    rw [priorTo,List.length_take,Nat.min_eq_left (List.idxOf_lt_length_of_mem m).le]
  rw [List.findIdx_append,List.findIdx_eq_length.mpr g,List.findIdx_cons] at e
  simp only [Nat.lt_irrefl,ite_false,b,Bool.false_eq_true,v,cond_false] at e
  rw [startAt,← e]
  push_cast
  ring
theorem rev_last (p : ℕ → Bool) (w : Word) :
    w.reverse.findIdx p + last p w = w.length := by
  induction w with
  | nil => simp [last]
  | cons i w ih =>
    rw [List.reverse_cons,List.findIdx_append,List.length_reverse,List.length_cons,last]
    by_cases h : w.reverse.findIdx p < w.length
    · have l : w.reverse.findIdx p < w.reverse.length := by simpa using h
      have z : w.reverse.any p = true := List.any_eq_true.mpr
        ⟨_,List.getElem_mem l,List.findIdx_getElem⟩
      rw [List.any_reverse] at z
      simp [List.any_cons,z,h]
      omega
    · have b : w.reverse.findIdx p = w.reverse.length := by
        have := List.findIdx_le_length (xs:=w.reverse) (p:=p)
        rw [List.length_reverse] at this ⊢
        omega
      have z : w.reverse.any p = false := List.any_eq_false.mpr
        (fun j t => by simp [List.findIdx_eq_length.mp b j t])
      rw [List.any_reverse] at z
      cases g : p i <;> simp [h,List.findIdx_cons,g,List.any_cons,z,last_zero z,Nat.add_comm]
theorem end_prefix (h : w.Nodup) (m : x ∈ w) (a : last p w ≤ w.idxOf x) :
    endsAt p (priorTo x w) = (w.idxOf x:ℚ) + 1 - last p w := by
  have n : (priorTo x w).Nodup := h.take
  have z : last p (priorTo x w) = last p w := by
    apply le_antisymm
    · apply (last_le n).mpr
      intro i k t
      have l := member_last h (List.take_subset _ _ k) t
      rw [← around m,List.idxOf_append_of_mem k] at l
      rw [around m] at l
      exact l
    · apply (last_le h).mpr
      intro i k t
      have y := member_last h k t
      have f : i ∈ priorTo x w := (in_take h k).mpr (Nat.lt_of_lt_of_le y a)
      have v := member_last n f t
      conv_lhs => rw [← around m,List.idxOf_append_of_mem f]
      exact v
  have u := rev_last p (priorTo x w)
  rw [z,show (priorTo x w).length = w.idxOf x by
    rw [priorTo,List.length_take,Nat.min_eq_left (List.idxOf_lt_length_of_mem m).le]] at u
  have eq := congrArg (fun n : ℕ => (n:ℚ)) u
  simp only [Nat.cast_add] at eq
  unfold endsAt startAt
  linarith
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
structure Valid (d : Word) (x y : ℕ) : Prop where
  t : Topological d
  px : x < d.length
  py : y < d.length
  ne : x ≠ y
  a : down d y x = false
  b : up d y x = false
namespace Valid
theorem of_pair (t : Topological d) (q : Rank.Parallel d x y) : Valid d x y := by
  obtain ⟨l,g,p⟩ := q
  exact ⟨t,by omega,g,by omega,p,Bool.eq_false_iff.mpr (fun h => Nat.lt_asymm l
    (down_small t h).2)⟩
theorem swap (u : Valid d x y) : Valid d y x := ⟨u.t,u.py,u.px,u.ne.symm,u.b,u.a⟩
theorem old (u : Valid d x y) : x ∈ (points d).erase y := mem_erase.mpr ⟨u.ne,mem_points.mpr u.px⟩
theorem low (u : Valid d x y) (m : e ∈ base d y) :
    lo d y e ≠ e.idxOf x + 1 := no_tie (nd m) ((inside m).mpr u.old) u.a
theorem high (u : Valid d x y) (m : e ∈ base d y) :
    hi d y e ≠ e.idxOf x := by
  intro r
  have g : e.findIdx (up d y) < e.length := by
    change hi d y e < e.length
    rw [r]
    exact List.idxOf_lt_length_of_mem ((inside m).mpr u.old)
  have f : up d y e[e.findIdx (up d y)] = true := List.findIdx_getElem
  change e.findIdx (up d y) = e.idxOf x at r
  simp [r,List.getElem_idxOf,u.b] at f
theorem upXY (u : Valid d x y) (m : w ∈ full d)
    (lt : w.idxOf x < w.idxOf y) : w.idxOf x < hi d y w := by
  have f := (top u.t).mp m
  have g : w.idxOf y+1 ≤ w.length := List.idxOf_lt_length_of_mem (every_index f u.py)
  have v : w.idxOf y+1 ≤ hi d y w :=
    (le_first (nd m) g).mpr (fun _ _ a => Rank.prior u.t a f)
  omega
end Valid
def openQ (d : Word) (x y : ℕ) (e : Word) :=
  lo d y e ≤ e.idxOf x ∧ e.idxOf x < hi d y e
abbrev allowed (d : Word) (x y : ℕ) :=
  slice (edge d) ((points d).erase y) x (down d y) (up d y)
abbrev forward (d : Word) (x y : ℕ) :=
  slice (edge d) (points d) x emptyHit (single y)
def X (d : Word) (x y : ℕ) (w : Word) : ℚ := (w.idxOf x:ℚ)+1-lo d y w
def L (d : Word) (x y : ℕ) (w : Word) : ℚ := (hi d y w:ℚ)-w.idxOf x
def D (x y : ℕ) (w : Word) : ℚ := (w.idxOf y:ℚ)-w.idxOf x
theorem ready_below {S : Points} (m : w ∈ laws (edge d) S) :
    (∀ i ∈ S, down d y i = true → i ∈ earlier x w) ↔ lo d y w ≤ w.idxOf x := by
  rw [lo,last_le (nd m)]
  exact ⟨fun u i a h => (earlier_before m ((inside m).mp a)).mp (u i ((inside m).mp a) h),
    fun u i a h => (earlier_before m a).mpr (u i ((inside m).mpr a) h)⟩
theorem mem_allowed (u : Valid d x y) : e ∈ allowed d x y ↔ e ∈ base d y ∧ openQ d x y e := by
  rw [allowed,Pivot.slice,occasion (strict u.t) u.old]
  refine and_congr_right (fun m => ?_)
  rw [Guard,openQ,ready_below m,hi,pass (nd m) ((inside m).mpr u.old) u.b]
  simp only [earlier,List.mem_toFinset]
theorem mem_forward (u : Valid d x y) :
    w ∈ forward d x y ↔ w ∈ full d ∧ w.idxOf x < w.idxOf y := by
  have h := mem_points.mpr u.px
  have k := mem_points.mpr u.py
  rw [forward,Pivot.slice,occasion (strict u.t) h]
  refine and_congr_right (fun m => ?_)
  have ne := distinct_index ((inside m).mpr h) ((inside m).mpr k) u.ne
  simp only [Guard,single,emptyHit,Bool.false_eq_true,false_implies,implies_true,true_and,
    decide_eq_false_iff_not]
  constructor
  · intro l
    have q : ¬w.idxOf y < w.idxOf x := fun a => l _ ((earlier_before m k).mpr a) rfl
    omega
  · intro l i g f
    subst i
    exact Nat.lt_asymm l ((earlier_before m k).mp g)
theorem left_law (u : Valid d x y) :
    (∑ e ∈ allowed d x y, X d x y e*L d x y e) * (#(allowed d x y):ℚ) ≤
      (∑ e ∈ allowed d x y, L d x y e) * (∑ e ∈ allowed d x y, X d x y e) := by
  have v := first_law (strict u.t) u.old (down d y) (up d y)
  have b (e) (m : e ∈ allowed d x y) :
      endsAt (down d y) (priorTo x e) = X d x y e ∧
        startAt (up d y) (later x e) = L d x y e := by
    obtain ⟨a,l,h⟩ := (mem_allowed u).mp m
    have q := (inside a).mpr u.old
    exact ⟨end_prefix (nd a) q l,start_suffix (nd a) q u.b h⟩
  rw [sum_congr rfl (fun e m => congrArg₂ (· * ·) (b e m).1 (b e m).2),
    sum_congr rfl (fun e m => (b e m).2),sum_congr rfl (fun e m => (b e m).1)] at v
  exact v
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
abbrev active (d : Word) (x y : ℕ) :=
  (forward d x y).filter (fun w => lo d y w ≤ w.idxOf x)
def reachAfter (d : Word) (x y : ℕ) (w : Word) := L d x y w - 1
theorem mem_active (u : Valid d x y) : w ∈ active d x y ↔
    w ∈ full d ∧ w.idxOf x < w.idxOf y ∧ lo d y w ≤ w.idxOf x := by
  rw [active,mem_filter,mem_forward u,and_assoc]
theorem ready_eq (m : w ∈ full d) :
    ready (points d) (down d y) (priorTo x w) = if lo d y w ≤ w.idxOf x then 1 else 0 := by
  classical
  have g := ready_below (y:=y) (x:=x) m
  simp only [earlier,List.mem_toFinset] at g
  simp only [Pivot.ready,g]
theorem right_law (u : Valid d x y) :
    (∑ w ∈ active d x y, reachAfter d x y w) * (#(forward d x y):ℚ) ≤
      (∑ w ∈ forward d x y, reachAfter d x y w) * (#(active d x y):ℚ) := by
  have v := second_law (strict u.t) (mem_points.mpr u.px) (mem_points.mpr u.py) (down d y)
    (target:=up d y) (fun _ _ h => h)
  have f (w) (m : w ∈ forward d x y) :
      startAt (up d y) (later x w) = L d x y w := by
    obtain ⟨a,b⟩ := (mem_forward u).mp m
    exact start_suffix (nd a) ((inside a).mpr (mem_points.mpr u.px)) u.b (u.upXY a b)
  have e (w) (m : w ∈ forward d x y) := ready_eq (x:=x) (y:=y) ((mem_forward u).mp m).1
  rw [sum_congr rfl (fun w m => congrArg₂ (· * ·) (e w m) (f w m)),sum_congr rfl f,
    sum_congr rfl e] at v
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at v
  unfold reachAfter
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  change ((∑ w ∈ active d x y, L d x y w) * (#(forward d x y):ℚ) ≤
    (∑ w ∈ forward d x y, L d x y w) * (#(active d x y):ℚ)) at v
  linarith only [v]
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
abbrev left (d : Word) (x y : ℕ) (e : Word) :=
  Finset.Icc (lo d y e) (min (hi d y e) (e.idxOf x))
abbrev right (d : Word) (x y : ℕ) (e : Word) :=
  Finset.Icc (max (lo d y e) (e.idxOf x + 1)) (hi d y e)
theorem mleft : k ∈ left d x y e ↔ Slots.Window d y e k ∧ k ≤ e.idxOf x := by
  simp only [left,mem_Icc,le_min_iff,Slots.Window,and_assoc]
theorem mright : k ∈ right d x y e ↔ Slots.Window d y e k ∧ e.idxOf x < k := by
  rw [right,mem_Icc,max_le_iff,Slots.Window]
  omega
theorem over_right (u : Valid d x y) (f : Word → ℚ) :
    (∑ w ∈ forward d x y, f w) =
      ∑ e ∈ base d y, ∑ k ∈ right d x y e, f (e.insertIdx k y) := by
  have v : forward d x y = (full d).filter (fun w => w.idxOf x < w.idxOf y) :=
    by ext w;rw [mem_forward u,mem_filter]
  rw [v,sum_filter,sum_slots u.t u.py]
  apply sum_congr rfl
  intro e m
  have z := (reduced u.t u.py).mp m
  have h : right d x y e = (interval d y e).filter
      (fun k => (e.insertIdx k y).idxOf x < (e.insertIdx k y).idxOf y) := by
    ext k
    rw [mright,mem_filter,legal_window]
    exact and_congr_right (fun l => (left_of z.fresh u.ne l.len).symm)
  rw [h,sum_filter]
theorem over_left (u : Valid d x y) (f : Word → ℚ) :
    (∑ w ∈ forward d y x, f w) =
      ∑ e ∈ base d y, ∑ k ∈ left d x y e, f (e.insertIdx k y) := by
  have v : forward d y x = (full d).filter (fun w => w.idxOf y < w.idxOf x) :=
    by ext w;rw [mem_forward u.swap,mem_filter]
  rw [v,sum_filter,sum_slots u.t u.py]
  apply sum_congr rfl
  intro e m
  have z := (reduced u.t u.py).mp m
  have h : left d x y e = (interval d y e).filter
      (fun k => (e.insertIdx k y).idxOf y < (e.insertIdx k y).idxOf x) := by
    ext k
    rw [mleft,mem_filter,legal_window]
    exact and_congr_right (fun l => (right_of z.fresh u.ne l.len).symm)
  rw [h,sum_filter]
theorem left_values (u : Valid d x y) (m : e ∈ base d y) (h : k ∈ left d x y e) :
    D x y (e.insertIdx k y) = (k:ℚ) - ((e.idxOf x:ℚ)+1) ∧
    X d x y (e.insertIdx k y) = X d x y e + 1 := by
  have z := (reduced u.t u.py).mp m
  obtain ⟨l,a⟩ := mleft.mp h
  simp only [D,X,(inserted z.fresh l.len).2,idx_after u.ne l.len,jump,
    if_neg (not_lt.mpr a),Nat.cast_add,Nat.cast_one,lo_fixed u.t z l]
  simp only [true_and]
  ring
theorem right_values (u : Valid d x y) (m : e ∈ base d y) (h : k ∈ right d x y e) :
    D x y (e.insertIdx k y) = (k:ℚ) - (e.idxOf x:ℚ) ∧
    X d x y (e.insertIdx k y) = X d x y e ∧
    reachAfter d x y (e.insertIdx k y) = L d x y e ∧
    ((lo d y (e.insertIdx k y) ≤ (e.insertIdx k y).idxOf x) ↔ openQ d x y e) := by
  have z := (reduced u.t u.py).mp m
  obtain ⟨l,a⟩ := mright.mp h
  have b := lt_of_lt_of_le a l.2
  simp only [D,X,reachAfter,L,(inserted z.fresh l.len).2,idx_after u.ne l.len,jump,
    if_pos a,lo_fixed u.t z l,hi_fixed u.t z l,Nat.cast_add,Nat.cast_one,openQ,b,and_true]
  simp only [true_and]
  ring
theorem positive_length (m : openQ d x y e) : (#(right d x y e):ℚ) = L d x y e := by
  rw [right,Nat.card_Icc,max_eq_right (by have := m.1;omega),L]
  have := m.2
  rw [Nat.add_sub_add_right,Nat.cast_sub (by omega)]
theorem negative_length (m : openQ d x y e) : (#(left d x y e):ℚ) = X d x y e := by
  rw [left,Nat.card_Icc,min_eq_right m.2.le,X,Nat.cast_sub (by have := m.1;omega)]
  simp
theorem endpoints (l r : ℕ) :
    2*(∑ k ∈ Finset.Icc l r, (k:ℚ)) = (#(Finset.Icc l r):ℚ)*((l:ℚ)+r) := by
  have h : (∑ k ∈ Finset.Icc l r, (k:ℚ)) =
      ∑ k ∈ Finset.Icc l r, ((l:ℚ)+r-k) := by
    symm
    apply sum_bij' (fun k _ => l+r-k) (fun k _ => l+r-k)
    · intro k g;rw [mem_Icc] at *;omega
    · intro k g;rw [mem_Icc] at *;omega
    · intro k g;rw [mem_Icc] at g;omega
    · intro k g;rw [mem_Icc] at g;omega
    · intro k g
      rw [mem_Icc] at g
      rw [Nat.cast_sub (by omega),Nat.cast_add]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  linarith
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
abbrev N (d : Word) : ℚ := Estimate.size d
abbrev Q (d : Word) (x y : ℕ) : ℚ := #(forward d x y)
abbrev P (d : Word) (x y : ℕ) : ℚ := Q d y x
abbrev R (d : Word) (x y : ℕ) : ℚ := #(active d x y)
abbrev A (d : Word) (x y : ℕ) : ℚ := #(allowed d x y)
abbrev B (d : Word) (x y : ℕ) : ℚ := (Rank.F d x y : ℚ)
abbrev M (d : Word) (x y : ℕ) : ℚ := (Rank.debt d x y : ℚ)
theorem split_all (u : Valid d x y) (f : Word → ℚ) :
    (∑ w ∈ forward d x y, f w) + (∑ w ∈ forward d y x, f w) = ∑ w ∈ full d, f w := by
  have p := sum_filter_add_sum_filter_not (full d) (fun w => w.idxOf x < w.idxOf y) f
  have l : (full d).filter (fun w => ¬w.idxOf x < w.idxOf y) = forward d y x := by
    ext w
    rw [mem_filter,mem_forward u.swap]
    refine and_congr_right (fun m => ?_)
    have ne := distinct_index ((inside m).mpr (mem_points.mpr u.px))
      ((inside m).mpr (mem_points.mpr u.py)) u.ne
    omega
  have g : (full d).filter (fun w => w.idxOf x < w.idxOf y) = forward d x y := by
    ext w;rw [mem_filter,mem_forward u]
  rwa [l,g] at p
theorem partition (u : Valid d x y) : Q d x y + P d x y = N d := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,size_eq u.t] using split_all u (fun _ => 1)
theorem vote_count (u : Valid d x y) : P d x y = (Rank.V d x y:ℚ) := by
  have h := of_events u.t (vote x y)
  have e : (full d).filter (fun w => w.idxOf y < w.idxOf x) = forward d y x := by
    ext w;rw [mem_filter,mem_forward u.swap]
  simp only [vote,inc,decide_eq_true_eq,sum_boole,e] at h
  simpa only [P,Q,Rank.V,Int.cast_natCast] using h
theorem regular (u : Valid d x y) : R d x y + B d x y = Q d x y := by
  have e : (full d).filter (fun w => w.idxOf x+1 < lo d y w) =
      (forward d x y).filter (fun w => ¬lo d y w ≤ w.idxOf x) := by
    ext w
    rw [mem_filter,mem_filter,mem_forward u,and_assoc]
    refine and_congr_right (fun m => ?_)
    have z := no_tie (nd m) ((inside m).mpr (mem_points.mpr u.px)) u.a
    have q : lo d y w ≤ w.idxOf y :=
      (last_le (nd m)).mpr (fun _ _ g => Rank.prior u.t g ((top u.t).mp m))
    unfold lo at *
    omega
  have h := of_events u.t (Rank.slow d x y)
  simp only [Rank.slow,inc,decide_eq_true_eq,sum_boole,e] at h
  unfold R B Q active Rank.F
  rw [Int.cast_natCast,← h,← Nat.cast_add,card_filter_add_card_filter_not]
theorem total_loss (u : Valid d x y) :
    (∑ w ∈ forward d y x, -D x y w) = M d x y := by
  have h := of_orders u.t (fun w => (Rank.minus w x y:Int))
  rw [← split_all u] at h
  have e (w) (m : w ∈ forward d x y) : ((Rank.minus w x y:Int):ℚ) = 0 := by
    have q := (mem_forward u).mp m
    simp [Rank.minus,Nat.sub_eq_zero_of_le q.2.le]
  have z (w) (m : w ∈ forward d y x) : ((Rank.minus w x y:Int):ℚ) = -D x y w := by
    have q := (mem_forward u.swap).mp m
    simp [Rank.minus,D,Nat.cast_sub q.2.le]
  rwa [sum_congr rfl e,sum_const_zero,zero_add,sum_congr rfl z] at h
theorem total_X (t : Topological d) (x y : ℕ) :
    (∑ w ∈ full d, X d x y w) = (Rank.H d x:ℚ)-Rank.M d (d.getD y 0) := by
  unfold Rank.H Rank.M
  rw [← of_orders t,← of_orders t,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  simp only [X,pos,Int.cast_add,Int.cast_natCast,Int.cast_one]
  rfl
theorem total_D (t : Topological d) (x y : ℕ) :
    (∑ w ∈ full d, D x y w) = (Rank.H d y:ℚ)-Rank.H d x := by
  unfold Rank.H
  rw [← of_orders t,← of_orders t,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  simp [D,pos]
theorem positive_sum (u : Valid d x y) :
    (∑ w ∈ forward d x y, D x y w) = (Rank.H d y:ℚ)-Rank.H d x+M d x y := by
  have h := total_D u.t x y
  have k := total_loss u
  rw [← split_all u] at h
  rw [sum_neg_distrib] at k
  linarith
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
open scoped Classical in
theorem active_sum (u : Valid d x y) (f g : Word → ℚ)
    (value : ∀ e ∈ base d y, ∀ k ∈ right d x y e, f (e.insertIdx k y) = g e) :
    (∑ w ∈ active d x y, f w) = ∑ e ∈ allowed d x y, L d x y e * g e := by
  have z : allowed d x y = (base d y).filter (openQ d x y) := by
    ext e;rw [mem_allowed u,mem_filter]
  rw [active,sum_filter,over_right u,z,sum_filter]
  apply sum_congr rfl
  intro e m
  have v (k) (a : k ∈ right d x y e) :
      (if lo d y (e.insertIdx k y) ≤ (e.insertIdx k y).idxOf x then f (e.insertIdx k y)
       else 0) = if openQ d x y e then g e else 0 := by
    simp only [(right_values u m a).2.2.2,value e m k a]
  rw [sum_congr rfl v,sum_const,nsmul_eq_mul]
  split
  · next a => rw [positive_length a]
  · simp
theorem regular_count (u : Valid d x y) : R d x y = ∑ e ∈ allowed d x y, L d x y e := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using active_sum u (fun _ => 1) (fun _ => 1)
    (by intros;rfl)
theorem active_X (u : Valid d x y) :
    (∑ w ∈ active d x y, X d x y w) = ∑ e ∈ allowed d x y, X d x y e*L d x y e := by
  rw [active_sum u _ (X d x y) (fun _ m _ a => (right_values u m a).2.1)]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)
theorem active_L (u : Valid d x y) :
    (∑ w ∈ active d x y, reachAfter d x y w) = ∑ e ∈ allowed d x y, L d x y e ^ 2 := by
  rw [active_sum u _ (L d x y) (fun _ m _ a => (right_values u m a).2.2.1)]
  simp only [pow_two]
theorem X_le (u : Valid d x y) :
    (∑ e ∈ allowed d x y, X d x y e) ≤ P d x y := by
  have h := over_left u (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [P,Q,h]
  have z : allowed d x y ⊆ base d y := fun _ m => ((mem_allowed u).mp m).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg z (by intros;positivity))
  exact sum_le_sum (fun _ m => (negative_length ((mem_allowed u).mp m).2).symm.le)
theorem reg_ge (u : Valid d x y) : A d x y ≤ R d x y := by
  rw [regular_count u]
  have h (e) (m : e ∈ allowed d x y) : (1:ℚ) ≤ L d x y e := by
    have q := ((mem_allowed u).mp m).2.2
    rw [L,le_sub_iff_add_le,add_comm]
    exact_mod_cast q
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum h
theorem adjacent_count (u : Valid d x y) : (Rank.distance d x y 1:ℚ) = A d x y := by
  classical
  have z : allowed d x y = (base d y).filter (openQ d x y) := by
    ext e;rw [mem_allowed u,mem_filter]
  rw [Rank.distance,Int.cast_natCast,← of_events u.t,sum_slots u.t u.py,A,z,← sum_boole]
  apply sum_congr rfl
  intro e m
  have g := (reduced u.t u.py).mp m
  have v (k) (a : k ∈ interval d y e) : inc (Rank.apart x y 1 (e.insertIdx k y)) =
      if k = e.idxOf x+1 then 1 else 0 := by
    have l := (legal_window.mp a).len
    simp only [inc,Rank.apart,(inserted g.fresh l).2,idx_after u.ne l,decide_eq_true_eq,jump]
    repeat' first | rfl | omega | split
  rw [sum_congr rfl v,sum_ite_eq']
  have b : e.idxOf x+1 ∈ interval d y e ↔ openQ d x y e := by
    have k := u.low m
    rw [interval,mem_Icc,openQ]
    omega
  simp only [b]
theorem adjacent_reverse (u : Valid d x y) : (Rank.distance d y x 1:ℚ) = A d x y := by
  classical
  have z : allowed d x y = (base d y).filter (openQ d x y) := by
    ext e;rw [mem_allowed u,mem_filter]
  rw [Rank.distance,Int.cast_natCast,← of_events u.t,sum_slots u.t u.py,A,z,← sum_boole]
  apply sum_congr rfl
  intro e m
  have g := (reduced u.t u.py).mp m
  have v (k) (a : k ∈ interval d y e) : inc (Rank.apart y x 1 (e.insertIdx k y)) =
      if k = e.idxOf x then 1 else 0 := by
    have l := (legal_window.mp a).len
    simp only [inc,Rank.apart,(inserted g.fresh l).2,idx_after u.ne l,decide_eq_true_eq,jump]
    repeat' first | rfl | omega | split
  rw [sum_congr rfl v,sum_ite_eq']
  have b : e.idxOf x ∈ interval d y e ↔ openQ d x y e := by
    have k := u.high m
    rw [interval,mem_Icc,openQ]
    omega
  simp only [b]
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
theorem adjacent_pos (u : Valid d x y) : 0 < A d x y := by
  classical
  have s := strict u.t
  let f (i : ℕ) := if edge d i x ∨ edge d i y then 0 else if i=x then 1 else 2
  have mono : ∀ i j, edge d i j → f i ≤ f j := by
    intro i j k
    unfold f
    split
    · exact Nat.zero_le _
    · next q =>
      have a : ¬(edge d j x ∨ edge d j y) := fun h =>
        q (h.imp (fun g => s.trans k g) (fun g => s.trans k g))
      have b : j ≠ x := by rintro rfl;exact q (.inl k)
      rw [if_neg a,if_neg b]
      split <;> omega
  let S := (points d).erase y
  obtain ⟨e,g,v⟩ := Balance.priority s S.nodup_toList f mono
  have m : e ∈ base d y := (strong s).mpr g
  have h : f x = 1 := by
    have q : ¬edge d x y := by simp [edge,u.a]
    simp [f,s.irrefl,q]
  have z : x ∈ S.toList := mem_toList.mpr u.old
  have a : lo d y e ≤ e.idxOf x := by
    apply (last_le (nd m)).mpr
    intro i b p
    apply v _ (mem_toList.mpr ((inside m).mp b)) _ z
    rw [h]
    have r : edge d i y := p
    simp [f,r]
  have b : e.idxOf x < hi d y e := by
    have l := List.idxOf_lt_length_of_mem ((inside m).mpr u.old)
    apply (le_first (nd m) (show e.idxOf x + 1 ≤ e.length from l)).mpr
    intro i g p
    apply v _ z _ (mem_toList.mpr ((inside m).mp g))
    have r : edge d y i := p
    have t : ¬edge d i y := fun c => s.irrefl _ (s.trans r c)
    have q : ¬edge d i x := fun c => by
      have j : up d y x = true := s.trans r c
      simp [u.b] at j
    have e : i ≠ x := by rintro rfl; simp [u.b] at p
    rw [h]
    simp [f,q,t,e]
  have c := card_pos.mpr (show (allowed d x y).Nonempty from
    ⟨_,(mem_allowed u).mpr ⟨m,a,b⟩⟩)
  unfold A
  exact_mod_cast c
theorem squares {α : Type} (S : Finset α) (f : α → ℚ) :
    (∑ i ∈ S, f i)^2 ≤ (#S:ℚ) * ∑ i ∈ S, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (f i ^ 2 + f j ^ 2 - 2*f i*f j) :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => by linarith only [sq_nonneg (f i-f j)]))
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul] at h
  linarith
theorem first_aggregate (u : Valid d x y) :
    (∑ w ∈ active d x y, X d x y w) * A d x y ≤ R d x y * P d x y := by
  rw [active_X u]
  have z := left_law u
  rw [← regular_count u] at z
  exact le_trans z (mul_le_mul_of_nonneg_left (X_le u) (by unfold R;positivity))
theorem second_aggregate (u : Valid d x y) :
    Q d x y * R d x y ≤ A d x y * ∑ w ∈ forward d x y, reachAfter d x y w := by
  have z := right_law u
  have a : 0 < A d x y := adjacent_pos u
  have r := lt_of_lt_of_le a (reg_ge u)
  have f := squares (allowed d x y) (L d x y)
  rw [← regular_count u,← active_L u] at f
  apply le_of_mul_le_mul_left _ r
  change _ * Q d x y ≤ _ * R d x y at z
  change _ ≤ A d x y * _ at f
  linarith only [mul_le_mul_of_nonneg_left z a.le,
    mul_le_mul_of_nonneg_left f (show 0 ≤ Q d x y by unfold Q;positivity)]
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
theorem left_batch (u : Valid d x y) (m : e ∈ base d y) :
    (∑ k ∈ left d x y e, X d x y (e.insertIdx k y)) ≤
      2 * ∑ k ∈ left d x y e, -D x y (e.insertIdx k y) := by
  rw [sum_congr rfl (fun _ z => (left_values u m z).2),
    sum_congr rfl (fun _ z => congrArg Neg.neg (left_values u m z).1),
    sum_neg_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have z := endpoints (lo d y e) (min (hi d y e) (e.idxOf x))
  have f : (↑(min (hi d y e) (e.idxOf x)) : ℚ) ≤ e.idxOf x := by
    exact_mod_cast min_le_right (hi d y e) (e.idxOf x)
  have g := mul_le_mul_of_nonneg_left f (show 0 ≤ (#(left d x y e):ℚ) by positivity)
  unfold left X at *
  linarith only [z,g]
theorem minor_X (u : Valid d x y) :
    (∑ w ∈ forward d y x, X d x y w) ≤ 2*M d x y := by
  rw [← total_loss u,over_left u,over_left u,mul_sum]
  exact sum_le_sum (fun _ m => left_batch u m)
theorem major_X (u : Valid d x y) :
    (∑ w ∈ forward d x y, X d x y w) + B d x y ≤ ∑ w ∈ active d x y, X d x y w := by
  have g := regular u
  have z : ∀ w ∈ forward d x y, X d x y w + 1 ≤
      if lo d y w ≤ w.idxOf x then X d x y w + 1 else 0 := by
    intro w m
    split
    · exact le_rfl
    · next a =>
      have q := (mem_forward u).mp m
      have l := no_tie (nd q.1) ((inside q.1).mpr (mem_points.mpr u.px)) u.a
      have h : w.idxOf x+1+1 ≤ lo d y w := by unfold lo at *;omega
      rw [X]
      have h' : (w.idxOf x:ℚ)+1+1 ≤ lo d y w := by exact_mod_cast h
      linarith
  have h := sum_le_sum z
  rw [← sum_filter,sum_add_distrib,sum_add_distrib] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  unfold R Q active at *
  linarith only [h,g]
theorem bound_X (u : Valid d x y) :
    A d x y * ((Rank.H d x:ℚ) - Rank.M d (d.getD y 0) + B d x y) ≤
      2*A d x y*M d x y+R d x y*P d x y := by
  rw [← total_X u.t,← split_all u]
  have z := add_le_add (major_X u) (minor_X u)
  linarith only [mul_le_mul_of_nonneg_left z (adjacent_pos u).le,first_aggregate u]
theorem right_batch (u : Valid d x y) (m : e ∈ base d y) :
    (∑ k ∈ right d x y e, (reachAfter d x y (e.insertIdx k y)+2-
      (if lo d y (e.insertIdx k y) ≤ (e.insertIdx k y).idxOf x then 1 else 0))) ≤
      2 * ∑ k ∈ right d x y e, D x y (e.insertIdx k y) := by
  classical
  have v (k) (a : k ∈ right d x y e) :
      reachAfter d x y (e.insertIdx k y)+2-
      (if lo d y (e.insertIdx k y) ≤ (e.insertIdx k y).idxOf x then 1 else 0) =
      L d x y e+2-(if openQ d x y e then 1 else 0) := by
    simp only [(right_values u m a).2.2.1,(right_values u m a).2.2.2]
  rw [sum_congr rfl v,sum_congr rfl (fun _ a => (right_values u m a).1),
    sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  have t := endpoints (max (lo d y e) (e.idxOf x+1)) (hi d y e)
  by_cases b : hi d y e ≤ e.idxOf x
  · have l : right d x y e = ∅ := by
      ext k
      simp only [mright,Slots.Window,notMem_empty,iff_false]
      omega
    rw [l]
    simp
  have g : (e.idxOf x:ℚ)+2-(if openQ d x y e then 1 else 0)
      ≤ (↑(max (lo d y e) (e.idxOf x+1)):ℚ) := by
    split
    · have p := le_max_right (lo d y e) (e.idxOf x+1)
      have q : (e.idxOf x:ℚ)+1 ≤ (↑(max (lo d y e) (e.idxOf x+1)):ℚ) := by exact_mod_cast p
      linarith
    · next a =>
      have r := u.low m
      have h : e.idxOf x+2 ≤ max (lo d y e) (e.idxOf x+1) := by unfold openQ at a;omega
      rw [sub_zero]
      exact_mod_cast h
  have p := mul_le_mul_of_nonneg_left g (show 0 ≤ (#(right d x y e):ℚ) by positivity)
  unfold right L at *
  linarith only [p,t]
theorem bound_D (u : Valid d x y) :
    Q d x y*R d x y+(Q d x y+B d x y)*A d x y ≤
      2*A d x y*((Rank.H d y:ℚ)-Rank.H d x+M d x y) := by
  have h : (∑ w ∈ forward d x y, (reachAfter d x y w+2-
      (if lo d y w ≤ w.idxOf x then 1 else 0))) ≤ 2 * ∑ w ∈ forward d x y, D x y w := by
    rw [over_right u,over_right u,mul_sum]
    exact sum_le_sum (fun _ m => right_batch u m)
  rw [positive_sum u,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  change _ + Q d x y*2 - R d x y ≤ _ at h
  have p := regular u
  linarith only [mul_le_mul_of_nonneg_left h (adjacent_pos u).le,second_aggregate u,
    congrArg (fun a => a * A d x y) p]
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Insert.Census Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
theorem enough (u : Valid d x y) (m : e ∈ allowed d x y) :
    lo d y e + Rank.between d x y ≤ e.idxOf x := by
  obtain ⟨g,q,_⟩ := (mem_allowed u).mp m
  have pm := (reduced u.t u.py).mp g
  let f (i : ℕ) := (d.getD x 0).testBit i &&
    decide ((d.getD y 0) &&& (d.getD i 0) = d.getD y 0)
  have p := ((strong (strict u.t)).mp g).2
  have r := (inside g).mpr u.old
  have b : ((List.range x).filter f) ⊆ (Finset.Ico (lo d y e) (e.idxOf x)).toList.map
      (fun i => e.getD i 0) := by
    intro i a
    obtain ⟨v,h⟩ := List.mem_filter.mp a
    have l := List.mem_range.mp v
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    have z : i ≠ y := by
      intro c
      subst i
      have hy : up d y x = true := left
      simp [u.b] at hy
    have k := pm.old (Nat.lt_trans l u.px) z
    have sm : lo d y e ≤ e.idxOf i := by
      apply (last_le pm.nd).mpr
      intro j t o
      have w : InMask (d.getD y 0) (d.getD i 0) := by
        apply (sub_true _ _).mp
        simpa [sub] using right
      exact p j t i k (w j o)
    refine List.mem_map.mpr ⟨e.idxOf i,mem_toList.mpr
      (Finset.mem_Ico.mpr ⟨sm,p i k x r left⟩),?_⟩
    rw [List.getD,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem k),Option.getD_some,
      List.getElem_idxOf]
  have z := List.Nodup.length_le_of_subset (List.nodup_range.filter f) b
  rw [List.length_map,Finset.length_toList,Nat.card_Ico] at z
  change lo d y e + (List.range x).countP f ≤ _
  rw [List.countP_eq_length_filter]
  omega
theorem limit (u : Valid d x y) :
    ((Rank.between d x y : ℚ)+1)*A d x y ≤ P d x y := by
  have p (e) (m : e ∈ allowed d x y) : (Rank.between d x y:ℚ)+1 ≤ X d x y e := by
    rw [X,le_sub_iff_add_le]
    have := enough u m
    exact_mod_cast (show Rank.between d x y+1+lo d y e ≤ e.idxOf x+1 by omega)
  have q := le_trans (sum_le_sum p) (X_le u)
  rw [sum_const,nsmul_eq_mul,mul_comm] at q
  exact q
theorem lower_mass (u : Valid d x y) (j : ℕ) (l : j ≤ Rank.between d x y) :
    A d x y ≤ (Rank.distance d y x (j+1):ℚ) := by
  have b : allowed d x y ⊆ base d y := fun _ h => ((mem_allowed u).mp h).1
  let f (e : Word) (k : ℕ) := inc (Rank.apart y x (j+1) (e.insertIdx k y))
  have g (e : Word) (k : ℕ) : 0 ≤ f e k := by unfold f inc;split <;> norm_num
  have r (e) (m : e ∈ allowed d x y) : (1:ℚ) ≤ ∑ k ∈ interval d y e, f e k := by
    obtain ⟨q,_,h⟩ := (mem_allowed u).mp m
    have z := enough u m
    let k := e.idxOf x - j
    have a : Slots.Window d y e k := by unfold Slots.Window k;omega
    have t : f e k = 1 := by
      have pm := (reduced u.t u.py).mp q
      simp only [f,inc,Rank.apart,(inserted pm.fresh a.len).2,idx_after u.ne a.len,jump,
        decide_eq_true_eq]
      rw [if_neg (show ¬e.idxOf x < k by unfold k;omega),if_pos (by unfold k;omega)]
    rw [← t]
    exact single_le_sum (f:=f e) (fun _ _ => g _ _) (legal_window.mpr a)
  rw [Rank.distance,Int.cast_natCast,← of_events u.t,sum_slots u.t u.py]
  have z := sum_le_sum r
  rw [sum_const,nsmul_eq_mul,mul_one] at z
  exact le_trans z (sum_le_sum_of_subset_of_nonneg b (fun e _ _ =>
    sum_nonneg (fun _ _ => g e _)))
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
theorem jump_erase (a : y ∈ w) (f : x ≠ y) :
    w.idxOf x = jump (w.idxOf y) ((w.erase y).idxOf x) := by
  have t := idx_after f (slot_after_erase a)
  rwa [insert_erased a] at t
theorem erase_before (a : y ∈ w) (b : w.idxOf x < w.idxOf y) :
    (w.erase y).idxOf x = w.idxOf x := by
  have ne : x ≠ y := by rintro rfl;omega
  have h := jump_erase a ne
  unfold jump at h
  split at h <;> omega
theorem erase_after (a : y ∈ w) (b : w.idxOf y < w.idxOf x) :
    (w.erase y).idxOf x + 1 = w.idxOf x := by
  have ne : x ≠ y := by rintro rfl;omega
  have h := jump_erase a ne
  unfold jump at h
  split at h <;> omega
theorem nearer (u : Valid d x y) (m : w ∈ full d)
    (g : w.idxOf y = w.idxOf x + (j+2)) :
    ∃ v ∈ full d, v.idxOf y = v.idxOf x + (j+1) := by
  classical
  let S := (points d).filter (fun k => w.idxOf x < w.idxOf k ∧ (k=y ∨ edge d k y))
  have p : y ∈ S := mem_filter.mpr ⟨mem_points.mpr u.py,by omega,.inl rfl⟩
  obtain ⟨k,h,z⟩ := Finset.exists_min_image S (fun i => w.idxOf i) ⟨y,p⟩
  obtain ⟨b,a,e⟩ := mem_filter.mp h
  have c := (inside m).mpr b
  have f := (top u.t).mp m
  have pm := erase_properties u.t f (mem_points.mp b)
  have ex := erase_before c a
  have n : x ≠ k := by rintro rfl;omega
  have l : lo d k (w.erase k) ≤ w.idxOf x := by
    apply (last_le pm.1.nd).mpr
    intro i _ q
    have r : edge d i y := e.elim (fun t => t ▸ q) (fun d => (strict u.t).trans q d)
    have ne : i ≠ x := by rintro rfl; simp [edge,u.a] at r
    have v := Rank.prior u.t q f
    have t := (down_small u.t q).2
    have b' := mem_points.mpr (Nat.lt_trans t (mem_points.mp b))
    have no := distinct_index ((inside m).mpr b') ((inside m).mpr (mem_points.mpr u.px)) ne
    rw [erase_before c v]
    by_contra o
    have d := z i (mem_filter.mpr ⟨b',by omega,.inr r⟩)
    omega
  rcases e with eq|e
  · subst k
    have t : Slots.Window d y (w.erase y) (w.idxOf y - 1) := by
      have := pm.2.2
      unfold Slots.Window
      omega
    refine ⟨_,(top u.t).mpr (pm.1.full u.t t),?_⟩
    rw [(inserted pm.1.fresh t.len).2,idx_after n t.len,ex,jump,if_pos (by omega)]
    omega
  · have v := Rank.prior u.t e f
    have t : Slots.Window d k (w.erase k) (w.idxOf x) :=
      ⟨l,le_trans a.le pm.2.2⟩
    refine ⟨_,(top u.t).mpr (pm.1.full u.t t),?_⟩
    have ky := (down_small u.t e).2
    have h' := erase_after c v
    rw [idx_after (Nat.ne_of_gt ky) t.len,idx_after n t.len,ex]
    unfold jump
    split <;> split <;> omega
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
def rho (d : Word) (x y j : ℕ) : ℚ := Rank.distance d x y (j+1)
def KahnSaks : Prop :=
  ∀ d : Word, Topological d → ∀ x y, x < d.length → y < d.length → x ≠ y →
    ∀ j : ℕ, rho d x y j * rho d x y (j+2) ≤ rho d x y (j+1) ^ 2
def tail (d : Word) (x y j : ℕ) : ℚ :=
  #{w ∈ full d | w.idxOf x + j < w.idxOf y}
def rem (d : Word) (x y j : ℕ) : ℚ :=
  ∑ w ∈ full d, (↑(w.idxOf y - (w.idxOf x+j)):ℚ)
theorem rho_eq (t : Topological d) (x y j : ℕ) :
    rho d x y j = (#{w ∈ full d | w.idxOf y = w.idxOf x+(j+1)}:ℚ) := by
  rw [rho,Rank.distance,Int.cast_natCast,← of_events t]
  simp only [Rank.apart,inc,decide_eq_true_eq,sum_boole]
theorem rho_contact (u : Valid d x y) : rho d x y 0 = A d x y := adjacent_count u
theorem rho_back (u : Valid d x y) : rho d y x 0 = A d x y := adjacent_reverse u
theorem rho_nn (d : Word) (x y i : ℕ) : 0 ≤ rho d x y i := by
  unfold rho Rank.distance;positivity
theorem tail_nn (d : Word) (x y i : ℕ) : 0 ≤ tail d x y i := by unfold tail;positivity
theorem rho_prev (u : Valid d x y) (p : 0 < rho d x y (j+1)) :
    0 < rho d x y j := by
  rw [rho_eq u.t,Nat.cast_pos,card_pos] at p ⊢
  obtain ⟨w,h⟩ := p
  obtain ⟨m,e⟩ := mem_filter.mp h
  obtain ⟨v,a,b⟩ := nearer u m (j:=j) e
  exact ⟨v,mem_filter.mpr ⟨a,b⟩⟩
theorem tail_zero (u : Valid d x y) : tail d x y 0 = Q d x y := by
  unfold tail Q
  congr 2
  ext w
  rw [mem_forward u,mem_filter,Nat.add_zero]
theorem rem_zero (t : Topological d) (x y : ℕ) : rem d x y 0 = M d y x := by
  have g := of_orders t (fun w => (Rank.minus w y x:Int))
  simpa only [rem,M,Rank.debt,Rank.minus,Int.cast_natCast,Nat.add_zero] using g
theorem tail_step (t : Topological d) (x y j : ℕ) :
    tail d x y j = rho d x y j + tail d x y (j+1) := by
  rw [rho_eq t,tail,tail,← sum_boole,← sum_boole,← sum_boole,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  split <;> split <;> split <;> first | omega | norm_num
theorem rem_step (d : Word) (x y j : ℕ) :
    rem d x y j = tail d x y j + rem d x y (j+1) := by
  rw [rem,tail,rem,← sum_boole,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  split
  · exact_mod_cast (show w.idxOf y - (w.idxOf x+j) = 1 + (w.idxOf y-(w.idxOf x+(j+1))) by omega)
  · simp [Nat.sub_eq_zero_of_le (by omega : w.idxOf y ≤ w.idxOf x+j),
      Nat.sub_eq_zero_of_le (by omega : w.idxOf y ≤ w.idxOf x+(j+1))]
theorem far (t : Topological d) (l : d.length ≤ j) :
    tail d x y j = 0 ∧ rem d x y j = 0 := by
  have e (w) (m : w ∈ full d) : w.idxOf y ≤ w.idxOf x+j := by
    have a := (mem_orders.mp ((top t).mp m)).1.length_eq
    rw [List.length_range] at a
    have b : w.idxOf y ≤ w.length := List.idxOf_le_length
    omega
  constructor
  · rw [tail,← sum_boole]
    exact sum_eq_zero (fun w m => if_neg (not_lt.mpr (e w m)))
  · exact sum_eq_zero (fun w m => by rw [Nat.sub_eq_zero_of_le (e w m)];rfl)
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
theorem ordered_rates {f : ℕ → ℚ} (nn : ∀ i, 0 ≤ f i)
    (prev : ∀ i, 0 < f (i+1) → 0 < f i)
    (step : ∀ i, f i * f (i+2) ≤ f (i+1) ^ 2) (l : i ≤ j) :
    f i * f (j+1) ≤ f (i+1) * f j := by
  induction j, l using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ j _ ih =>
    rcases (nn (j+2)).eq_or_lt with a|a
    · rw [← a,mul_zero]
      exact mul_nonneg (nn _) (nn _)
    have h := prev (j+1) a
    have g := prev j h
    apply le_of_mul_le_mul_left _ g
    linarith only [mul_le_mul_of_nonneg_left ih h.le,
      mul_le_mul_of_nonneg_left (step j) (nn i)]
theorem log_rho (ks : KahnSaks) (u : Valid d x y) (l : i ≤ j) :
    rho d x y i * rho d x y (j+1) ≤ rho d x y (i+1) * rho d x y j :=
  ordered_rates (rho_nn _ _ _) (fun _ => rho_prev u) (ks d u.t x y u.px u.py u.ne) l
theorem log_sum (ks : KahnSaks) (u : Valid d x y) (l : i ≤ j) :
    rho d x y i * tail d x y (j+1) ≤ rho d x y (i+1) * tail d x y j := by
  suffices ∀ n j, i ≤ j → d.length ≤ j+n →
      rho d x y i * tail d x y (j+1) ≤ rho d x y (i+1) * tail d x y j from
    this d.length j l (by omega)
  intro n
  induction n with
  | zero =>
    intro j _ g
    rw [(far (x:=x) (y:=y) u.t (by omega : d.length ≤ j+1)).1,mul_zero]
    exact mul_nonneg (rho_nn _ _ _ _) (tail_nn _ _ _ _)
  | succ n ih =>
    intro j h g
    have z := ih (j+1) (by omega) (by omega)
    rw [tail_step u.t x y (j+1),tail_step u.t x y j]
    linarith only [z,log_rho ks u h]
theorem log_tail_step (ks : KahnSaks) (u : Valid d x y) (i : ℕ) :
    tail d x y i * tail d x y (i+2) ≤ tail d x y (i+1)^2 := by
  have k := log_sum ks u (Nat.le_refl i)
  have f := tail_step u.t x y i
  have g := tail_step u.t x y (i+1)
  rw [show rho d x y i = tail d x y i-tail d x y (i+1) by linarith,
      show rho d x y (i+1) = tail d x y (i+1)-tail d x y (i+2) by linarith] at k
  linarith only [k]
theorem log_tail (ks : KahnSaks) (u : Valid d x y) (l : i ≤ j) :
    tail d x y i * tail d x y (j+1) ≤ tail d x y (i+1)*tail d x y j :=
  ordered_rates (tail_nn _ _ _) (fun k a => by
    rw [tail_step u.t]
    exact add_pos_of_nonneg_of_pos (rho_nn _ _ _ _) a) (log_tail_step ks u) l
theorem hazard (ks : KahnSaks) (u : Valid d x y) (l : i ≤ j) :
    rho d x y i * tail d x y j ≤ tail d x y i * rho d x y j := by
  have k := log_tail ks u l
  have f := tail_step u.t x y i
  have g := tail_step u.t x y j
  rw [show rho d x y i = tail d x y i-tail d x y (i+1) by linarith,
      show rho d x y j = tail d x y j-tail d x y (j+1) by linarith]
  linarith only [k]
theorem residual (ks : KahnSaks) (u : Valid d x y) (i : ℕ) :
    rho d x y i * rem d x y i ≤ (tail d x y i)^2 := by
  suffices ∀ n j, i ≤ j → d.length ≤ j+n →
      rho d x y i * rem d x y j ≤ tail d x y i * tail d x y j by
    simpa [pow_two] using this d.length i (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro j _ g
    obtain ⟨a,b⟩ := far (x:=x) (y:=y) u.t (j:=j) (by omega)
    simp [a,b]
  | succ n ih =>
    intro j h g
    have z := ih (j+1) (by omega) (by omega)
    rw [rem_step,tail_step u.t x y j]
    have f := hazard ks u h
    rw [tail_step u.t x y j] at f
    linarith only [f,z]
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
theorem enough_tail (u : Valid d x y) (i n : ℕ) (e : i+n ≤ Rank.between d x y) :
    ((n:ℚ)+1)*A d x y ≤ tail d y x i := by
  induction n generalizing i with
  | zero =>
    rw [tail_step u.t]
    have g := lower_mass u i (by omega)
    change A d x y ≤ rho d y x i at g
    push_cast
    linarith only [g,tail_nn d y x (i+1)]
  | succ n ih =>
    rw [tail_step u.t,Nat.cast_succ]
    have g := lower_mass u i (by omega)
    change A d x y ≤ rho d y x i at g
    linarith only [g,ih (i+1) (by omega)]
theorem prefix_cost (ks : KahnSaks) (u : Valid d x y) (i n : ℕ)
    (e : i+n ≤ Rank.between d x y) :
    A d x y * rem d y x i ≤ (tail d y x i)^2 - (n:ℚ)*A d x y*tail d y x i/2 := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_div,sub_zero]
    have p : 0 ≤ rem d y x i := sum_nonneg (fun _ _ => by positivity)
    exact le_trans (mul_le_mul_of_nonneg_right (lower_mass u i (by omega)) p)
      (residual ks u.swap i)
  | succ n ih =>
    have f := ih (i+1) (by omega)
    have a := (adjacent_pos u).le
    have r := lower_mass u i (by omega)
    change A d x y ≤ rho d y x i at r
    have t : tail d y x (i+1) ≤ tail d y x i-A d x y := by
      conv_rhs => rw [tail_step u.t]
      linarith only [r]
    have k : 0 ≤ tail d y x i-A d x y+tail d y x (i+1)-(n:ℚ)*A d x y/2 := by
      linarith only [t,enough_tail u (i+1) n (by omega),a,tail_nn d y x (i+1)]
    have g := mul_nonneg (sub_nonneg.mpr t) k
    have h := mul_nonneg (sub_nonneg.mpr (enough_tail u _ _ e)) a
    rw [rem_step,Nat.cast_succ]
    rw [Nat.cast_succ] at h
    linarith only [f,g,h]
theorem debt_bound (ks : KahnSaks) (u : Valid d x y) :
    A d x y * M d x y ≤ (P d x y)^2 - (Rank.between d x y:ℚ) * P d x y * A d x y/2 := by
  have g := prefix_cost ks u 0 (Rank.between d x y) (by omega)
  rw [tail_zero u.swap,rem_zero u.t] at g
  change _ ≤ (P d x y)^2 - (Rank.between d x y:ℚ)*A d x y*P d x y/2 at g
  linarith
end Gaps
end
end

section
namespace Estimate
open Cover Insert Tercio Slots Rank Insert.Census
namespace Control
variable {p a B m R X G : ℚ}
def den (b : ℚ) : ℚ := q₀*(1-b+q₀)
def num (b : ℚ) : ℚ := ((1-q₀)*(1-q₀-b)-2*q₀^2)/2
theorem positive_factors (v : B ≤ 1/4) : 0 < den B ∧ 0 < num B := by
  unfold den num q₀
  constructor <;> linarith
theorem sharpen (u : Control p a B m R X G) (l : 0 ≤ p) (e : p ≤ q₀) (v : B ≤ 1/4) :
    a*(X+B+m*q₀) ≤ den B ∧ num B ≤ a*(G-(1-q₀+B)/2-m*q₀/2) := by
  have t := u.positive
  have k := u.limit
  have y := sub_nonneg.mpr e
  have r : 0 ≤ 1-B+p+q₀-m*a := by linarith
  have s : 0 ≤ 2-B+p+q₀+a-m*a := by linarith
  unfold den num
  constructor
  · linarith only [u.cost,u.left,mul_nonneg y r]
  · linarith only [u.cost,u.right,mul_nonneg y s]
theorem joined (u : Control p a B m R X G) (l : 0 ≤ p) (e : p ≤ q₀) (v : B ≤ 1/4) :
    num B*(X+B+m*q₀) ≤ den B*(G-(1-q₀+B)/2-m*q₀/2) := by
  obtain ⟨r,s⟩ := u.sharpen l e v
  obtain ⟨d,n⟩ := positive_factors v
  apply le_of_mul_le_mul_left _ u.positive
  linarith only [mul_le_mul_of_nonneg_left r n.le,mul_le_mul_of_nonneg_left s d.le]
theorem nested (u : Control p a 0 m R X G) (l : 0 ≤ p) (e : p ≤ q₀) (mx : m ≤ 11)
    (hx : X ≤ 14) : 1/3+(X+m)/4-100*err ≤ G := by
  have v := u.joined l e (by norm_num)
  unfold den num q₀ at v
  unfold err
  linarith only [v,mx,hx]
theorem delayed (u : Control p a B m R X G) (l : 0 ≤ p) (e : p ≤ q₀) (f : 0 ≤ m)
    (w : 0 ≤ B) (v : B ≤ 1/4) (hx : X ≤ 25) :
    (1-3*B)*X ≤ (4-3*B)*(G-1/3+130*err) := by
  have h := u.joined l e v
  obtain ⟨d,n⟩ := positive_factors v
  have qm := mul_nonneg f (by norm_num [q₀] : 0 ≤ q₀)
  have l₀ : num B * X ≤ den B * (G-(1-q₀)/2) := by
    linarith only [h, mul_nonneg n.le qm,mul_nonneg n.le w,
      mul_nonneg d.le w,mul_nonneg d.le qm]
  let delta := (1-3*B)*den B-(4-3*B)*num B
  have v2 := mul_nonneg w (sub_nonneg.mpr v)
  have lo : 0 ≤ delta := by
    unfold delta den num q₀
    linarith only [w,v,v2,sq_nonneg B]
  have hi : delta ≤ 5*err*(4-3*B)*den B := by
    unfold delta den num err q₀
    linarith only [w,v,v2,sq_nonneg B]
  have bp : 0 ≤ 4-3*B := by linarith
  have a1 := mul_le_mul_of_nonneg_left l₀ bp
  have a2 := mul_le_mul_of_nonneg_left hx lo
  have a3 := mul_nonneg bp d.le
  apply le_of_mul_le_mul_left _ d
  dsimp only [delta] at a2 hi
  rw [qdef] at a1
  unfold err at a1 hi ⊢
  linarith only [a1,a2,hi,a3]
end Control
theorem rev_nn {d : Word} (t : Topological d) (x y : Nat) : 0 ≤ rev d x y := by
  exact div_nonneg (by unfold Rank.V;positivity) (spos t).le
theorem delay_of_limits {d : Word} (t : Topological d) (q : Gap.Rare d)
    (localEst : Local d)
    (u : ∀ i j, Parallel d i j → Limits d i j) : Delay d := by
  constructor
  · intro i j r g size
    have z := u i j r
    have b : prior d i j = 0 := by simp [prior,no_delay t g]
    unfold Limits at z
    rw [b] at z
    apply z.nested (rev_nn t i j) (rev_le t q r.1 r.2.1)
    · have h : Rank.between d i j ≤ 11 := by
        unfold Rank.between
        have l := List.countP_le_length (l:=List.range i)
          (p:=fun k => (d.getD i 0).testBit k &&
            decide ((d.getD j 0) &&& (d.getD k 0) = d.getD j 0))
        rw [List.length_range] at l
        omega
      exact_mod_cast h
    · have hpos : 0 ≤ mark d (d.getD j 0) :=
        div_nonneg (by exact_mod_cast M_nonneg _ _) (spos t).le
      have m := (localEst.displacement i (lt_trans r.1 r.2.1)).2
      have lx : (i:ℚ) ≤ 11 := by exact_mod_cast (show i ≤ 11 by omega)
      unfold Chord.D at m
      linarith
  · intro i j r v
    apply (u i j r).delayed (rev_nn t i j) (rev_le t q r.1 r.2.1) (by positivity)
      (prior_nn t i j) v
    have l := (localEst.whole i j r.1 r.2.1).1
    have h := localEst.shortWait j r.2.1
    have a1 : (i:ℚ) < j := by exact_mod_cast r.1
    unfold wait at h
    unfold err at l
    linarith
end Estimate
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
theorem totals (ks : KahnSaks) (u : Valid d x y) :
    Estimate.Limits d x y := by
  have n : 0 < N d := Estimate.spos u.t
  have q : R d x y = N d-P d x y-B d x y := by linarith only [partition u,regular u]
  have z : Q d x y = N d-P d x y := by linarith only [partition u]
  have f := bound_X u
  have g := bound_D u
  rw [q] at f
  rw [q,z] at g
  unfold Estimate.Limits Estimate.rev Estimate.atom Estimate.prior Estimate.loss Estimate.h
    Estimate.mark
  rw [← vote_count u,adjacent_count u]
  change Estimate.Control (P d x y/N d) (A d x y/N d) (B d x y/N d) _
    (M d x y/N d) ((Rank.H d x:ℚ)/N d-(Rank.M d (d.getD y 0):ℚ)/N d)
    ((Rank.H d y:ℚ)/N d-(Rank.H d x:ℚ)/N d)
  constructor
  · exact div_pos (adjacent_pos u) n
  · field_simp
    linarith only [limit u]
  · field_simp
    linarith only [debt_bound ks u]
  · field_simp
    linarith only [f]
  · field_simp
    linarith only [g]
theorem delay (ks : KahnSaks) (t : Topological d) (p : Gap.Rare d) (r : Estimate.Local d) : Estimate.Delay d :=
  Estimate.delay_of_limits t p r (fun _ _ h => totals ks (.of_pair t h))
def Core : Prop := ∀ d : Word, Topological d → Gap.Rare d → 4 ≤ d.length →
    Estimate.Local (raiseBy 100 d)
theorem from_core (ks : KahnSaks) (u : Core) : Rank.Inputs := by
  apply Estimate.sufficient
  intro d t q h
  obtain ⟨a,b⟩ := raise_rare t q 100
  exact ⟨u d t q h,delay ks a b (u d t q h)⟩
open Insert.Census
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {p : List α} {W : List (List α)}
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
theorem first_product {r : Rel} {S : Points} (s : Strict r) (p : x ∈ S) :
    first r S x * reach r (single x) S ≤ 1 := by
  let f := reach r (single x)
  have z : f S = 1+∑ i ∈ S, first r S i * step (single x) f S i :=
    hit_walk s (single x) S
  rw [← add_sum_erase _ _ p,show step (single x) f S x = 0 by simp [Pivot.step,single],mul_zero,
    zero_add] at z
  have b (i) (m : i ∈ S.erase x) :
      first r S i * step (single x) f S i ≤ first r S i*f S := by
    obtain ⟨n,q⟩ := mem_erase.mp m
    by_cases v : Free r S i
    · have h : single x i = false := by simp [single,n]
      have g := reach_up s (notMem_erase i S) (v.erase i) h
      rw [insert_erase q] at g
      rw [Pivot.step,h,if_neg (by decide : false ≠ true)]
      exact mul_le_mul_of_nonneg_left g (first_nn s _ _)
    · simp [first_zero v]
  have g := sum_le_sum b
  rw [← sum_mul,sum_erase_eq_sub (f:=first r S) p,dist s ⟨_,p⟩] at g
  change first r S x * f S ≤ 1
  linarith only [z,g]
theorem single_pos (x : ℕ) (w : Word) : w.findIdx (single x) = w.idxOf x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.findIdx_cons,List.idxOf_cons,ih]
    by_cases e : i = x
    · simp [single,e]
    · simp [single,e,beq_eq_false_iff_ne.mpr e]
theorem actual_height (t : Topological d) (x : ℕ) :
    reach (edge d) (single x) (points d) = Estimate.h d x := by
  have h : startAt (single x) = fun w => ((pos w x):ℚ) := by
    funext w
    simp [startAt,single_pos,pos]
  rw [reach,score,h,of_orders t,Pivot.mass,size_eq t]
  rfl
theorem minimal_code (t : Topological d) (a : x < d.length) :
    Free (edge d) (points d) x ↔ d.getD x 0 = 0 := by
  constructor
  · intro l
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro e
    have q := (down_small t (x:=x) (i:=i) e).2
    exact l i (mem_points.mpr (q.trans a)) e
  · intro z i _ b
    rw [edge,down,z,Nat.zero_testBit] at b
    contradiction
theorem choices_size (t : Topological d) : #(choices (edge d) (points d)) = d.count 0 := by
  have u : (List.range d.length).map (fun i => d.getD i 0) = d := by
    apply List.ext_getElem
    · simp
    · intro i a b
      simp [List.getD,List.getElem?_eq_getElem b]
  let f := (fun x : ℕ => x == 0) ∘ (fun i => d.getD i 0)
  have h : (List.range d.length).countP f = d.count 0 := by
    rw [List.count_eq_countP,← u, List.countP_map]
    simp only [u]
    rfl
  have g : choices (edge d) (points d) = ((List.range d.length).filter f).toFinset := by
    ext x
    simp only [selected,mem_points,List.mem_toFinset,List.mem_filter,List.mem_range]
    exact and_congr_right (fun m => by simp [minimal_code t m,f])
  rw [g,List.toFinset_card_of_nodup (List.nodup_range.filter f),← List.countP_eq_length_filter,h]
theorem leading (t : Topological d) (p : x < d.length) :
    first (edge d) (points d) x =
    (#{w ∈ full d | Pivot.front w = x}:ℚ) / N d := by
  let f (w : Word) : ℚ := if Pivot.front w = x then 1 else 0
  have a := by_first (strict t) (show (points d).Nonempty from ⟨x,mem_points.mpr p⟩) f
  have v (i : ℕ) (w : Word) : f (i::w) = if i=x then 1 else 0 := by rfl
  simp only [v,sum_ite_irrel,sum_const,nsmul_eq_mul,mul_one,mul_zero,sum_ite_eq'] at a
  change (∑ w ∈ full d, if Pivot.front w = x then (1:ℚ) else 0) = _ at a
  rw [sum_boole] at a
  rw [a]
  by_cases q : Free (edge d) (points d) x
  · rw [if_pos (selected.mpr ⟨mem_points.mpr p,q⟩),first_eq q,Pivot.mass,Pivot.mass]
    change _ / (↑(#(full d)):ℚ) = _
    rw [size_eq t,N]
  · simp [selected,q,first_zero q]
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
theorem leads_small (t : Topological d) (q : Gap.Rare d) (a : 0 < x) (p : x < d.length) :
    first (edge d) (points d) x ≤ Estimate.q₀ := by
  rw [leading t p]
  have z : {w ∈ full d | Pivot.front w = x} ⊆ {w ∈ full d | vote 0 x w = true} := by
    intro w m
    obtain ⟨m,e⟩ := mem_filter.mp m
    apply mem_filter.mpr
    refine ⟨m,?_⟩
    cases w with
    | nil =>
      have u := (inside m).mpr (mem_points.mpr p)
      contradiction
    | cons i l =>
      change i=x at e
      subst i
      simp [vote,Nat.ne_of_gt a]
  have b := of_events t (vote 0 x)
  simp only [inc,sum_boole] at b
  have v := card_le_card z
  have g : (#{w ∈ full d | Pivot.front w = x}:ℚ) ≤ (Rank.V d 0 x:ℚ) := by
    rw [Rank.V,Int.cast_natCast,← b]
    exact_mod_cast v
  exact le_trans (div_le_div_of_nonneg_right g (Estimate.spos t).le) (Estimate.rev_le t q a p)
theorem lead_big (t : Topological d) (q : Gap.Rare d) (p : 0 < d.length) (e : d.count 0 = 2) :
    1-Estimate.q₀ ≤ first (edge d) (points d) 0 := by
  let S := points d
  let r := edge d
  have j := mem_points.mpr p
  have l : d.getD 0 0 = 0 := by
    rw [List.getD,List.getElem?_eq_getElem p,Option.getD_some]
    have := t.earlier _ p
    simp only [Nat.pow_zero] at this
    omega
  have b : 0 ∈ choices r S := selected.mpr ⟨j,(minimal_code t p).mpr l⟩
  have k : #(choices r S) = 2 := (choices_size t).trans e
  have h : #((choices r S).erase 0) = 1 := by rw [card_erase_of_mem b,k]
  obtain ⟨i,u⟩ := card_eq_one.mp h
  have m : i ∈ (choices r S).erase 0 := by rw [u];simp
  obtain ⟨ne,z⟩ := mem_erase.mp m
  have g := leads_small t q (Nat.pos_of_ne_zero ne) (mem_points.mp (selected.mp z).1)
  have f : ∑ i ∈ choices r S, first r S i = 1 := by
    rw [← dist (strict t) (show S.Nonempty from ⟨0,j⟩)]
    apply sum_subset (fun x hx => (selected.mp hx).1)
    intro x hx a
    exact first_zero (fun c => a (selected.mpr ⟨hx,c⟩))
  rw [← add_sum_erase _ _ b,u,sum_singleton] at f
  change first r S i ≤ Estimate.q₀ at g
  change 1-Estimate.q₀ ≤ first r S 0
  linarith
theorem first_bound (t : Topological d) (q : Gap.Rare d) (e : d.count 0 = 2) :
    Estimate.h d 0 ≤ 3/2+3*Estimate.err := by
  have p := List.count_le_length (a:=0) (l:=d)
  have v : 0 < d.length := by omega
  have z := first_product (strict t) (mem_points.mpr v)
  have l := reach_nn (strict t) (single 0) (points d)
  rw [← actual_height t]
  have f := mul_le_mul_of_nonneg_right (lead_big t q v e) l
  unfold Estimate.q₀ at f
  unfold Estimate.err
  linarith only [z,f]
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {S : Points}
theorem insert_free (t : Topological d) (px : x ∈ S) (m : e ∈ laws (edge d) (S.erase x))
    (h : Slots.Window d x e k) : e.insertIdx k x ∈ laws (edge d) S := by
  have a : x ∉ e := by simp [inside m]
  have z := List.perm_insertIdx x e h.len
  have f : (x::e).Perm S.toList := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨a,nd m⟩) (nodup_toList _)]
    intro i
    rw [List.mem_cons,inside m,mem_erase,mem_toList]
    by_cases v : i=x <;> simp [v,px]
  rw [strong (strict t)]
  refine ⟨z.trans f,?_⟩
  intro i v j u p
  have l := (down_small t p).2
  have b := List.mem_cons.mp (z.subset v)
  have g := List.mem_cons.mp (z.subset u)
  by_cases r : j=x
  · subst j
    have ne := Nat.ne_of_lt l
    exact (left_of a ne h.len).mpr ((last_le (nd m)).mp h.1 i (b.resolve_left ne) p)
  by_cases q : i=x
  · subst i
    exact (right_of a r h.len).mpr ((le_first (nd m) h.len).mp h.2 j (g.resolve_left r) p)
  exact (neither q r h.len).mpr (((strong (strict t)).mp m).2
    i (b.resolve_left q) j (g.resolve_left r) p)
theorem erase_free (t : Topological d) (px : x ∈ S) (m : w ∈ laws (edge d) S) :
    w.erase x ∈ laws (edge d) (S.erase x) ∧ Slots.Window d x (w.erase x) (w.idxOf x) := by
  have a := (inside m).mpr px
  have h := slot_after_erase a
  have n := nd m
  have z : x ∉ w.erase x := List.Nodup.not_mem_erase n
  have f : ∀ i, i ∈ w.erase x ↔ i ≠ x ∧ i ∈ w := by
    intro i
    by_cases e : i=x
    · simp [e,z]
    · simp [List.mem_erase_of_ne e,e]
  have v := ((strong (strict t)).mp m).2
  have b : w.erase x ∈ laws (edge d) (S.erase x) := by
    rw [strong (strict t)]
    constructor
    · rw [List.perm_ext_iff_of_nodup (n.erase _) (nodup_toList _)]
      simp [f,inside m]
    · intro i j k l g
      have p := (f _).mp j
      have q := (f _).mp l
      apply (neither p.1 q.1 h).mp
      rw [insert_erased a]
      exact v i p.2 k q.2 g
  refine ⟨b,?_⟩
  constructor
  · apply (last_le (nd b)).mpr
    intro i j l
    have p := (f _).mp j
    apply (left_of z p.1 h).mp
    rw [insert_erased a]
    exact v _ p.2 _ a l
  · apply (le_first (nd b) h).mpr
    intro i j l
    have p := (f _).mp j
    apply (right_of z p.1 h).mp
    rw [insert_erased a]
    exact v _ a _ p.2 l
theorem general_slots (t : Topological d) (px : x ∈ S) (f : Word → ℚ) :
    (∑ w ∈ laws (edge d) S, f w) =
    ∑ e ∈ laws (edge d) (S.erase x), ∑ k ∈ interval d x e, f (e.insertIdx k x) := by
  rw [← sum_fiberwise_of_maps_to (g:=fun w : Word => w.erase x)
    (fun _ m => (erase_free t px m).1)]
  apply sum_congr rfl
  intro e m
  have z : x ∉ e := by simp [inside m]
  symm
  apply sum_bij' (fun k _ => e.insertIdx k x) (fun w _ => w.idxOf x)
  · intro k h
    exact mem_filter.mpr ⟨insert_free t px m (legal_window.mp h),
      (inserted z (legal_window.mp h).len).1⟩
  · intro w h
    obtain ⟨a,rfl⟩ := mem_filter.mp h
    exact legal_window.mpr (erase_free t px a).2
  · intro k h
    exact (inserted z (legal_window.mp h).len).2
  · intro w h
    obtain ⟨a,rfl⟩ := mem_filter.mp h
    exact insert_erased ((inside a).mpr px)
  · intros; rfl
theorem nonzero_window (t : Topological d) (m : e ∈ laws (edge d) S) (y : ℕ) :
    lo d y e ≤ hi d y e := by
  apply (last_le (nd m)).mpr
  intro i p q
  by_cases l : hi d y e < e.length
  · have g : up d y e[hi d y e] = true := List.findIdx_getElem
    have v := ((strong (strict t)).mp m).2 _ p _ (List.getElem_mem l) ((strict t).trans q g)
    rwa [(nd m).idxOf_getElem] at v
  exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem p) (Nat.le_of_not_gt l)
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {p : ℕ → Bool}
theorem ins_any (b : p x = false) (l : i ≤ e.length) :
    (e.insertIdx i x).any p = e.any p := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨j,h,g⟩
    rcases (List.mem_insertIdx l).mp h with rfl|u
    · simp [b] at g
    · exact ⟨j,u,g⟩
  · rintro ⟨j,h,g⟩
    exact ⟨j,(List.mem_insertIdx l).mpr (.inr h),g⟩
theorem ins_last (b : p x = false) (l : i ≤ e.length) :
    last p (e.insertIdx i x) = if last p e ≤ i then last p e else last p e+1 := by
  induction i generalizing e with
  | zero =>
    rw [List.insertIdx_zero,last,List.any_cons,b,Bool.false_or]
    cases g : e.any p with
    | false => simp [last_zero g]
    | true =>
      have u : 0 < last p e := by
        cases e with
        | nil => simp at g
        | cons j v => simp [last,g]
      simp [Nat.not_le.mpr u]
  | succ i ih =>
    cases e with
    | nil => simp at l
    | cons j v =>
      have a : i ≤ v.length := by simpa using l
      simp only [List.insertIdx_succ_cons,last]
      cases u : (p j || v.any p) <;> simp only [List.any_cons,ins_any b a,ih a,u,Bool.false_eq_true,ite_true,ite_false]
      repeat' first | rfl | omega | split
theorem ins_first (b : p x = false) (l : i ≤ e.length) :
    (e.insertIdx i x).findIdx p = jump i (e.findIdx p) := by
  induction i generalizing e with
  | zero => simp [List.findIdx_cons,b,jump]
  | succ i ih =>
    cases e with
    | nil => simp at l
    | cons j v =>
      have a : i ≤ v.length := by simpa using l
      cases c : p j <;> simp only [List.insertIdx_succ_cons,List.findIdx_cons,ih a,jump,c,cond_true,cond_false] <;>
        repeat' first | rfl | omega | split
theorem update (u : Valid d x y) (l : i ≤ e.length) :
    lo d y (e.insertIdx i x) = (if lo d y e ≤ i then lo d y e else lo d y e+1) ∧
    hi d y (e.insertIdx i x) = (if hi d y e < i then hi d y e else hi d y e+1) :=
  ⟨ins_last u.a l,ins_first u.b l⟩
theorem update_width (u : Valid d x y) (l : i ≤ e.length) (a : lo d y e ≤ hi d y e) :
    #(interval d y (e.insertIdx i x)) =
      #(interval d y e) + (if i ∈ interval d y e then 1 else 0) := by
  simp only [interval,Nat.card_Icc,(update u l).1,(update u l).2,mem_Icc]
  repeat' first | rfl | omega | split
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
abbrev bare (d : Word) (x y : ℕ) := laws (edge d) (((points d).erase y).erase x)
theorem bare_symm (d : Word) (x y : ℕ) : bare d x y = bare d y x := by
  rw [bare,bare,erase_right_comm]
theorem fresh_x (m : e ∈ bare d x y) : x ∉ e := by simp [inside m]
theorem fresh_y (m : e ∈ bare d x y) : y ∉ e := fresh_x (bare_symm d x y ▸ m)
theorem two_slots (u : Valid d x y) (f : Word → ℚ) :
    (∑ w ∈ full d, f w) = ∑ e ∈ bare d x y, ∑ i ∈ interval d x e,
      ∑ k ∈ interval d y (e.insertIdx i x), f ((e.insertIdx i x).insertIdx k y) := by
  rw [sum_slots u.t u.py]
  exact general_slots u.t u.old _
theorem to_left (u : Valid d x y) (l : i ≤ e.length) (a : j ≤ i) :
    j ∈ interval d y (e.insertIdx i x) ↔ j ∈ interval d y e := by
  rw [interval,interval,mem_Icc,mem_Icc,(update u l).1,(update u l).2]
  repeat' first | omega | split
theorem to_right (u : Valid d x y) (l : i ≤ e.length) (a : i ≤ j) :
    j+1 ∈ interval d y (e.insertIdx i x) ↔ j ∈ interval d y e := by
  rw [interval,interval,mem_Icc,mem_Icc,(update u l).1,(update u l).2]
  repeat' first | omega | split
theorem split_cut (u : Valid d x y) (l : i ≤ e.length) (f : ℕ → ℚ) :
    (∑ k ∈ interval d y (e.insertIdx i x), f k) =
    ∑ j ∈ interval d y e, ((if j ≤ i then f j else 0) +
      (if i ≤ j then f (j+1) else 0)) := by
  rw [sum_add_distrib,← sum_filter,← sum_filter,
    ← sum_filter_add_sum_filter_not (interval d y (e.insertIdx i x)) (fun k => k ≤ i)]
  congr 1
  · apply sum_congr _ (by intros;rfl)
    ext j
    rw [mem_filter,mem_filter,and_comm,and_comm (a:=j ∈ interval d y e)]
    exact and_congr_right (to_left u l)
  · symm
    refine sum_bij' (fun j _ => j+1) (fun k _ => k-1) ?_ ?_ ?_ ?_ ?_
    · intro j h
      obtain ⟨p,q⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(to_right u l q).mpr p,by omega⟩
    · intro j h
      obtain ⟨p,q⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨(to_right u l (show i ≤ j-1 by omega)).mp ?_,by omega⟩
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    · intros;rfl
    · intro j h
      obtain ⟨_,q⟩ := mem_filter.mp h
      omega
    · intros;rfl
def weave (F : ℕ → ℕ → ℚ) (i j : ℕ) :=
  (if j ≤ i then F (i+1) j else 0) + (if i ≤ j then F i (j+1) else 0)
def tile (I J : Finset ℕ) (F : ℕ → ℕ → ℚ) := ∑ i ∈ I, ∑ j ∈ J, weave F i j
theorem knit (u : Valid d x y) (m : e ∈ bare d x y) (p : i ∈ interval d x e)
    (F : ℕ → ℕ → ℚ) :
    (∑ k ∈ interval d y (e.insertIdx i x),
      F (((e.insertIdx i x).insertIdx k y).idxOf x) (((e.insertIdx i x).insertIdx k y).idxOf y)) =
    ∑ j ∈ interval d y e, weave F i j := by
  have l := (legal_window.mp p).len
  have v : y ∉ e.insertIdx i x := by
    rw [List.mem_insertIdx l]
    simp [fresh_y m,u.ne.symm]
  rw [split_cut u l]
  apply sum_congr rfl
  intro j b
  rw [weave]
  congr 1
  · split
    · next a =>
      have t := (legal_window.mp ((to_left u l a).mpr b)).len
      rw [(inserted v t).2,idx_after u.ne t,(inserted (fresh_x m) l).2,jump,if_neg (not_lt.mpr a)]
    · rfl
  · split
    · next a =>
      have t := (legal_window.mp ((to_right u l a).mpr b)).len
      rw [(inserted v t).2,idx_after u.ne t,(inserted (fresh_x m) l).2,jump,if_pos (by omega)]
    · rfl
theorem tiles (u : Valid d x y) (F : ℕ → ℕ → ℚ) :
    (∑ w ∈ full d, F (w.idxOf x) (w.idxOf y)) =
      ∑ e ∈ bare d x y, tile (interval d x e) (interval d y e) F := by
  rw [two_slots u]
  exact sum_congr rfl (fun _ m => sum_congr rfl (fun _ p => knit u m p F))
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {I J : Finset ℕ}
def off (I J : Finset ℕ) (k : ℕ) : ℕ := #{i ∈ I | i+k ∈ J}
theorem diagonal (I J : Finset ℕ) : off I J 0 = #(I ∩ J) := by
  rw [off]
  congr 1
theorem offset_tile (I J : Finset ℕ) (k : ℕ) :
    tile I J (fun i j => if j=i+(k+1) then 1 else 0) = (off I J k:ℚ) := by
  rw [tile,off,← sum_boole]
  apply sum_congr rfl
  intro i _
  have f (j : ℕ) :
      weave (fun i j => if j=i+(k+1) then 1 else 0) i j =
        if j=i+k then 1 else 0 := by
    unfold weave
    have b : (j+1=i+(k+1)) ↔ j=i+k := by omega
    by_cases v : j ≤ i
    · simp [v,show j ≠ i+1+(k+1) by omega,b]
      omega
    · simp [v,show i ≤ j by omega,b]
  rw [sum_congr rfl (fun j _ => f j),sum_ite_eq']
theorem distribution (u : Valid d x y) (k : ℕ) :
    rho d x y k = ∑ e ∈ bare d x y, (off (interval d x e) (interval d y e) k:ℚ) := by
  rw [rho_eq u.t,← sum_boole,tiles u (fun i j => if j=i+(k+1) then 1 else 0)]
  exact sum_congr rfl (fun _ _ => offset_tile _ _ _)
theorem overlap (u : Valid d x y) :
    A d x y = ∑ e ∈ bare d x y, (#(interval d x e ∩ interval d y e):ℚ) := by
  simp only [← rho_contact u,distribution u,diagonal]
theorem off_Icc (a b c d k : ℕ) :
    off (Icc a b) (Icc c d) k = min (b+k) d + 1 - max (a+k) c := by
  rw [off,← Nat.card_Icc]
  refine card_bij (fun i _ => i+k) ?_ ?_ ?_
  · intro i h
    simp only [mem_filter,mem_Icc] at h ⊢
    omega
  · intro i _ j _ e;omega
  · intro i h
    rw [mem_Icc] at h
    refine ⟨i-k,?_,by omega⟩
    simp only [mem_filter,mem_Icc]
    omega
theorem separated_gap (u : Valid d x y) (m : e ∈ bare d x y) :
    hi d x e + 1 ≠ lo d y e := by
  intro h
  obtain ⟨i,b,q,g⟩ := reaches (p:=down d y) (nd m) h.symm
  have r : e.findIdx (up d x) < e.length := by
    change hi d x e < e.length
    rw [← g];exact List.idxOf_lt_length_of_mem b
  have z : up d x e[e.findIdx (up d x)] = true := List.findIdx_getElem
  change e.idxOf i = e.findIdx (up d x) at g
  simp only [← g,List.getElem_idxOf] at z
  have eq : down d y x = true := (strict u.t).trans z q
  simp [u.a] at eq
theorem center {a b c d : ℕ} (p : b+1 ≠ c) (q : d+1 ≠ a) :
    off (Icc a b) (Icc c d) 1 + off (Icc c d) (Icc a b) 1 ≤
       2 * off (Icc a b) (Icc c d) 0 := by
  simp only [off_Icc]
  omega
theorem flanks {a b c d : ℕ} (p : b+1 ≠ c) :
    off (Icc a b) (Icc c d) 1 ≤
       off (Icc a b) (Icc c d) 0 + off (Icc a b) (Icc c d) 2 := by
  simp only [off_Icc]
  omega
theorem next_bound (u : Valid d x y) :
    rho d x y 1 + rho d y x 1 ≤ 2*A d x y := by
  rw [← rho_contact u,distribution u 0,distribution u 1,distribution u.swap 1,
    bare_symm d y x,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro e m
  have p := separated_gap u m
  have q := separated_gap u.swap (by rwa [bare_symm d y x])
  unfold interval
  exact_mod_cast center p q
theorem isolated_bound (u : Valid d x y) :
    rho d x y 1 ≤ A d x y + rho d x y 2 := by
  rw [← rho_contact u,distribution u 0,distribution u 1,distribution u 2,← sum_add_distrib]
  apply sum_le_sum
  intro e m
  have p := separated_gap u m
  unfold interval
  exact_mod_cast flanks (a:=lo d x e) (d:=hi d y e) p
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {I J : Finset ℕ}
abbrev width (d : Word) (x : ℕ) (e : Word) : ℚ := #(interval d x e)
abbrev overlapSize (I J : Finset ℕ) : ℚ := #(I ∩ J)
def placements (I J : Finset ℕ) : ℚ := (#I:ℚ)*#J+overlapSize I J
def mid (I J : Finset ℕ) : ℚ := ((#I:ℚ)+#J)/2
theorem width_nat (t : Topological d) {S : Points} (m : e ∈ laws (edge d) S) (x : ℕ) :
    width d x e = (hi d x e:ℚ) + 1 - lo d x e := by
  have v := nonzero_window t m x
  rw [width,interval,Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
theorem width_pos (t : Topological d) {S : Points} (m : e ∈ laws (edge d) S) (x : ℕ) :
    1 ≤ width d x e := by
  rw [width_nat t m,le_sub_iff_add_le,add_comm]
  exact_mod_cast Nat.add_le_add_right (nonzero_window t m x) 1
theorem wait_width (t : Topological d) (p : y < d.length) (m : e ∈ base d y) :
    2*(∑ k ∈ interval d y e, X d y y (e.insertIdx k y)) =
    width d y e * (width d y e+1) := by
  have z := (reduced t p).mp m
  have eq (k) (a : k ∈ interval d y e) :
      X d y y (e.insertIdx k y) = (k:ℚ)+1-lo d y e := by
    have l := legal_window.mp a
    rw [X,(inserted z.fresh l.len).2,lo_fixed t z l]
  rw [sum_congr rfl eq,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  have h := endpoints (lo d y e) (hi d y e)
  change 2*(∑ k ∈ interval d y e, (k:ℚ)) = width d y e * _ at h
  have g := width_nat t m y
  unfold width at h g ⊢
  linarith only [h,congrArg (fun q => q*(#(interval d y e):ℚ)) g]
theorem wait_full (t : Topological d) (p : y < d.length) :
    2*(Rank.W d y:ℚ) = ∑ e ∈ base d y, width d y e*(width d y e+1) := by
  rw [Rank.W,Int.cast_sub,← total_X t,sum_slots t p,mul_sum]
  exact sum_congr rfl (fun _ m => wait_width t p m)
theorem sizes (t : Topological d) (p : y < d.length) :
    N d = ∑ e ∈ base d y, width d y e := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,size_eq t] using sum_slots t p (fun _ => 1)
theorem width_change (u : Valid d x y) (m : e ∈ bare d x y) (p : i ∈ interval d x e) :
    width d y (e.insertIdx i x) = width d y e +
      if i ∈ interval d y e then (1:ℚ) else 0 := by
  rw [width,width,update_width u (legal_window.mp p).len (nonzero_window u.t m y)]
  split <;> simp
theorem over_cards (I J : Finset ℕ) :
    (∑ i ∈ I, if i ∈ J then (1:ℚ) else 0) = overlapSize I J := by
  rw [sum_boole,overlapSize]
  have h : I.filter (fun i => i ∈ J) = I ∩ J := by ext; simp
  rw [h]
theorem total_placements (u : Valid d x y) :
    N d = ∑ e ∈ bare d x y, placements (interval d x e) (interval d y e) := by
  rw [sizes u.t u.py,general_slots u.t u.old]
  apply sum_congr rfl
  intro e m
  rw [sum_congr rfl (fun _ p => width_change u m p),sum_add_distrib,sum_const,nsmul_eq_mul,over_cards]
  rfl
theorem wait_tiled (u : Valid d x y) :
    2*(Rank.W d y:ℚ) = ∑ e ∈ bare d x y,
      (placements (interval d x e) (interval d y e) + overlapSize (interval d x e) (interval d y e)) *
        (width d y e+1) := by
  rw [wait_full u.t u.py,general_slots u.t u.old]
  apply sum_congr rfl
  intro e m
  have v (i) (p : i ∈ interval d x e) :
      width d y (e.insertIdx i x)*(width d y (e.insertIdx i x)+1) =
      (width d y e+2*(if i ∈ interval d y e then 1 else 0))*(width d y e+1) := by
    rw [width_change u m p]
    split <;> ring
  rw [sum_congr rfl v,← sum_mul,sum_add_distrib,← mul_sum,over_cards,sum_const,nsmul_eq_mul]
  unfold placements width
  ring
theorem waits (u : Valid d x y) :
    ((Rank.W d x:ℚ)+Rank.W d y) = ∑ e ∈ bare d x y,
      (placements (interval d x e) (interval d y e) + overlapSize (interval d x e) (interval d y e)) *
        (mid (interval d x e) (interval d y e)+1) := by
  have g := wait_tiled u.swap
  rw [bare_symm d y x] at g
  apply mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0)
  rw [mul_add,g,wait_tiled u,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro e _
  unfold placements width mid overlapSize
  rw [inter_comm (interval d y e)]
  ring
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {I J : Finset ℕ}
theorem count_offsets (I J F : Finset ℕ) :
    (∑ k ∈ F, off I J k) ≤ I.card * J.card := by
  let f (i k : ℕ) := if i+k ∈ J then 1 else (0:ℕ)
  have h (k : ℕ) : off I J k = ∑ i ∈ I, f i k := by
    rw [off,← Nat.cast_id (#{i ∈ I | i+k ∈ J}),← sum_boole]
  have z (i : ℕ) : (∑ k ∈ F, f i k) ≤ J.card := by
    have q : #{k ∈ F | i+k ∈ J} ≤ J.card := by
      apply card_le_card_of_injOn (fun k => i+k)
      · intro k m;exact (mem_filter.mp m).2
      · intro k _ l _ p;exact Nat.add_left_cancel p
    simpa [f,sum_boole] using q
  rw [sum_congr rfl (fun k _ => h k),sum_comm]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=I) (fun i _ => z i)
theorem shrink_Icc (a b c d o k : ℕ) :
    off (Icc a b) (Icc c d) k ≤ o + off (Icc (a+o) b) (Icc (c+o) d) k := by
  rw [off_Icc,off_Icc]
  omega
theorem clip_size {a b o : ℕ} (h : o ≤ #(Icc a b)) :
    (#(Icc (a+o) b):ℚ) = (#(Icc a b):ℚ)-o := by
  rw [← Nat.cast_sub h,Nat.card_Icc,Nat.card_Icc]
  congr 1
  omega
theorem excess (a b c d : ℕ) (F : Finset ℕ) :
    let I := Icc a b
    let J := Icc c d
    let o := overlapSize I J
    (∑ k ∈ F, ((off I J k:ℚ)-o)) ≤ ((#I:ℚ)-o)*((#J:ℚ)-o) := by
  intro I J o
  let t := #(I ∩ J)
  have v := clip_size (a:=a) (b:=b) (o:=t) (card_le_card inter_subset_left)
  have w := clip_size (a:=c) (b:=d) (o:=t) (card_le_card inter_subset_right)
  have r (k) : (off I J k:ℚ)-o ≤ (off (Icc (a+t) b) (Icc (c+t) d) k:ℚ) := by
    rw [sub_le_iff_le_add,add_comm]
    change (↑(off _ _ _):ℚ) ≤ (t:ℚ) + _
    exact_mod_cast shrink_Icc a b c d t k
  apply le_trans (sum_le_sum (s:=F) (fun k _ => r k))
  change _ ≤ ((#(Icc a b):ℚ)-t)*((#(Icc c d):ℚ)-t)
  rw [← v,← w,← Nat.cast_sum]
  exact_mod_cast count_offsets (Icc (a+t) b) (Icc (c+t) d) F
def beforeMass (I J : Finset ℕ) : ℚ := ∑ i ∈ I, ∑ j ∈ J, if j ≤ i then 1 else 0
theorem tri (I : Finset ℕ) :
    2*beforeMass I I = (#I:ℚ)*#I+#I := by
  let f (i j : ℕ) := if j ≤ i then (1:ℚ) else 0
  have g : (∑ i ∈ I, ∑ j ∈ I, f j i) = beforeMass I I := by rw [sum_comm];rfl
  have e (i j) : f i j+f j i = 1+(if i=j then 1 else 0) := by
    rcases lt_trichotomy i j with l|l|l
    · simp [f,l.le,l.ne,not_le.mpr l]
    · simp [l,f]
    · simp [f,l.le,l.ne.symm, not_le.mpr l]
  rw [two_mul,← g]
  conv_lhs => lhs;rw [sum_comm]
  rw [← sum_add_distrib]
  simp only [← sum_add_distrib,e]
  have p (i) (m : i ∈ I) : (∑ j ∈ I, ((1:ℚ)+if i=j then 1 else 0)) = (#I:ℚ)+1 := by
    simp [sum_add_distrib,sum_ite_eq,m]
  rw [sum_congr rfl p,sum_const,nsmul_eq_mul]
  ring
theorem before_lower (I J : Finset ℕ) :
    overlapSize I J * overlapSize I J + overlapSize I J ≤ 2*beforeMass I J := by
  have l : beforeMass (I ∩ J) (I ∩ J) ≤ beforeMass I J := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (inter_subset_left (s₂:=J))
      (by intros;exact sum_nonneg (fun _ _ => by split <;> norm_num)))
    exact sum_le_sum (fun _ _ => sum_le_sum_of_subset_of_nonneg inter_subset_right
      (by intros;split <;> norm_num))
  rw [overlapSize,← tri]
  linarith
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
def squareMass (I J : Finset ℕ) := (#I:ℚ)*#J*mid I J
def totalK (d : Word) (x y : ℕ) : ℚ :=
  ∑ e ∈ bare d x y, squareMass (interval d x e) (interval d y e)
theorem before_count (u : Valid d x y) :
    P d x y = ∑ e ∈ bare d x y, beforeMass (interval d x e) (interval d y e) := by
  let f (i j : ℕ) := if j < i then (1:ℚ) else 0
  have g : (∑ w ∈ full d, f (w.idxOf x) (w.idxOf y)) = P d x y := by
    have z : (full d).filter (fun w => w.idxOf y < w.idxOf x) = forward d y x := by
      ext w;rw [mem_forward u.swap,mem_filter]
    unfold f
    rw [sum_boole,z]
  have k (i j) : weave f i j = if j ≤ i then 1 else 0 := by
    unfold weave f
    by_cases h : j ≤ i
    · simp [h,show j < i+1 by omega]
      omega
    · simp [h,show ¬j+1 < i by omega]
  rw [← g,tiles u f]
  simp only [tile,k,beforeMass]
theorem area_gain (a b c d : ℕ) (F : Finset ℕ) :
    let I := Icc a b
    let J := Icc c d
    let o := overlapSize I J
    let n := placements I J
    (n+o)*(mid I J+1)-2*n+o-2*beforeMass I J+
      (∑ k ∈ F, ((off I J k:ℚ)-o)) ≤ squareMass I J := by
  have v := excess a b c d F
  have r := before_lower (Icc a b) (Icc c d)
  dsimp only [squareMass,mid,placements] at *
  linarith only [v,r]
theorem signs (u : Valid d x y) (F : Finset ℕ) :
    (Rank.W d x:ℚ)+Rank.W d y-2*N d+A d x y-2*P d x y+
      (∑ k ∈ F, (rho d x y k - A d x y)) ≤ totalK d x y := by
  have g : (∑ k ∈ F, (rho d x y k-A d x y)) =
      ∑ e ∈ bare d x y, ∑ k ∈ F, ((off (interval d x e) (interval d y e) k:ℚ) -
        overlapSize (interval d x e) (interval d y e)) := by
    rw [sum_comm (s:=bare d x y)]
    apply sum_congr rfl
    intro k _
    rw [distribution u,overlap u,sum_sub_distrib]
  rw [g,waits u,total_placements u,overlap u,before_count u,mul_sum,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact sum_le_sum (fun e _ => area_gain (lo d x e) (hi d x e) (lo d y e) (hi d y e) F)
end Gaps
end
end

section
namespace Envelope
variable {x y t b v u : ℚ} {n k : ℕ}
def R (x : ℚ) := (512+x)/(512-x)
def E (x : ℚ) := (R x)^256
def poly (x : ℚ) := 1+x+x^2/2+x^3/6+x^4/24
theorem R_pos (l : 0 ≤ x) (h : x ≤ 4) : 0 < R x :=
  div_pos (by linarith) (by linarith)
theorem E_pos (l : 0 ≤ x) (h : x ≤ 4) : 0 < E x := pow_pos (R_pos l h) _
theorem R_mono (e : x ≤ y) (h : y ≤ 4) : R x ≤ R y := by
  rw [R,R,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith
theorem mono (l : 0 ≤ x) (e : x ≤ y) (h : y ≤ 4) : E x ≤ E y :=
  pow_le_pow_left₀ (R_pos l (e.trans h)).le (R_mono e h) _
theorem R_super (l : 0 ≤ x) (r : 0 ≤ y) (h : x+y ≤ 4) :
    R x * R y ≤ R (x+y) := by
  unfold R
  rw [div_mul_div_comm,div_le_div_iff₀ (by exact mul_pos (by linarith) (by linarith))
    (by linarith)]
  linarith only [mul_nonneg (mul_nonneg l r) (add_nonneg l r)]
theorem super (l : 0 ≤ x) (r : 0 ≤ y) (h : x+y ≤ 4) :
    E x * E y ≤ E (x+y) := by
  rw [E,E,E,← mul_pow]
  exact pow_le_pow_left₀
    (mul_nonneg (R_pos l (by linarith)).le (R_pos r (by linarith)).le) (R_super l r h) _
@[simp] theorem zero : E 0 = 1 := by norm_num [E,R]
theorem powers (l : 0 ≤ x) (h : n*x ≤ 4) : E x ^ n ≤ E (n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at h ⊢
    rw [pow_succ]
    have v : 0 ≤ (n:ℚ)*x := by positivity
    exact le_trans (mul_le_mul_of_nonneg_right (ih (by linarith)) (E_pos l (by linarith)).le)
      (super v l h)
theorem lower_double (l : 0 ≤ x) : poly (2*x) ≤ poly x ^ 2 := by
  unfold poly
  linarith only [pow_nonneg l 5,pow_nonneg l 6,pow_nonneg l 7,pow_nonneg l 8]
theorem lower_many (l : 0 ≤ x) (j : ℕ) :
    poly (2^j*x) ≤ poly x ^ (2^j:ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ,pow_mul,mul_comm (2^j:ℚ),mul_assoc]
    have w : 0 ≤ 2^j*x := by positivity
    exact le_trans (lower_double w) (pow_le_pow_left₀ (by unfold poly;positivity) ih _)
theorem lower (l : 0 ≤ x) (h : x ≤ 4) : poly x ≤ E x := by
  have v := lower_many (show 0 ≤ x/256 by positivity) 8
  rw [show (2:ℚ)^8*(x/256)=x by ring, show (2:ℕ)^8=256 by decide] at v
  apply le_trans v
  unfold E
  apply pow_le_pow_left₀ (by unfold poly;positivity)
  rw [R,le_div_iff₀ (by linarith)]
  unfold poly
  linarith only [pow_nonneg l 3,pow_nonneg l 4,pow_nonneg l 5]
theorem tangent (l : 0 ≤ x) (h : x ≤ 4) : 1+x ≤ E x := by
  apply le_trans _ (lower l h)
  unfold poly
  linarith only [pow_nonneg l 2,pow_nonneg l 3,pow_nonneg l 4]
end Envelope
end

section
namespace Envelope
variable {x y t b v u : ℚ} {n k : ℕ}
def w (v : ℚ) := (12*v+12*v^2+v^3)/(12+18*v+6*v^2)
theorem w_pos (l : 0 ≤ v) : 0 ≤ w v := by unfold w;positivity
theorem w_small (l : 0 ≤ v) : w v ≤ v := by
  rw [w,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg v,pow_nonneg l 3]
set_option maxHeartbeats 800000 in
theorem w_lower (l : 0 ≤ v) : 1+v ≤ poly (w v) := by
  let d := 12+18*v+6*v^2
  have p : 0 < d := by unfold d;positivity
  have e : 24*d^4 * (poly (w v)-(1+v)) =
      3456*v^6+12096*v^7+15984*v^8+9552*v^9+2280*v^10+72*v^11+v^12 := by
    change 24*d^4 * (poly ((12*v+12*v^2+v^3)/d)-(1+v)) = _
    unfold poly
    field_simp
    unfold d
    ring
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right _ (show 0 < 24*d^4 by positivity)
  rw [e];positivity
theorem upper (l : 0 ≤ v) (b : v ≤ 1) : 1+v ≤ E (w v) :=
  le_trans (w_lower l) (lower (w_pos l) (by linarith [w_small l]))
theorem w_eq (l : 0 ≤ v) :
    w v = 2*v/(2+v) + v^3/(6*(2+v)*(1+v)) := by
  unfold w
  field_simp
  ring
theorem w_lo (l : 0 ≤ v) : 2*v/(2+v) ≤ w v := by
  rw [w_eq l]
  exact le_add_of_nonneg_right (by positivity)
theorem w_half (l : 0 < v) :
    (1/v + 1/2)*w v = 1+v^2/(12*(1+v)) := by
  rw [w_eq l.le]
  field_simp
  ring
theorem w_one (l : 0 < v) :
    (1/v + 1)*w v = 1+v/2-v^2/(3*(2+v)) := by
  rw [w_eq l.le]
  field_simp
  ring
theorem ratio_inc (l : 0 ≤ x) (h : x ≤ y) :
    x^2/(6*(2+x)*(1+x)) ≤ y^2/(6*(2+y)*(1+y)) := by
  have g : 0 ≤ y := l.trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*(x+y)+3*x*y by positivity)]
theorem fractional (l : 0 ≤ v) (p : 0 ≤ u) (b : u ≤ 1) :
    w (u*v) ≤ u*w v + v^2/(4*(2+v)) := by
  have a := mul_nonneg p l
  have z := mul_le_mul_of_nonneg_left (ratio_inc a (mul_le_of_le_one_left l b)) a
  have f : 2*(u*v)/(2+u*v) ≤ u*(2*v/(2+v)) + v^2/(4*(2+v)) := by
    field_simp
    linarith only [mul_nonneg (sq_nonneg (1-2*u)) (sq_nonneg v), mul_nonneg p (pow_nonneg l 3)]
  rw [w_eq a,w_eq l]
  rw [← mul_div_assoc,← pow_succ' (u*v) 2,mul_assoc u v,← mul_div_assoc v,← pow_succ' v 2] at z
  linarith only [f,z]
end Envelope
end

section
namespace Envelope
variable {x y t b v u : ℚ} {n k : ℕ}
def lift (v : ℚ) (k : ℕ) (u : ℚ) := (1+v)^k*(1+u*v)
def err (v : ℚ) := v^2/(4*(2+v))
theorem err_le (l : 0 ≤ v) : err v ≤ v^2/8 := by
  rw [err,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [pow_nonneg l 3]
theorem interpolate (l : 0 ≤ v) (b : v ≤ 1) (p : 0 ≤ u) (q : u ≤ 1)
    (bound : ((k:ℚ)+u)*w v + err v ≤ t) (h : t ≤ 4) :
    lift v k u ≤ E t := by
  have a := mul_nonneg p l
  have av := (mul_le_of_le_one_left l q).trans b
  have c := w_pos l
  have g : 0 ≤ (k:ℚ)*w v := by positivity
  have z : (k:ℚ)*w v+w (u*v) ≤ t := by
    unfold err at bound
    linarith only [fractional l p q,bound]
  have e := w_pos a
  have r := powers c (n:=k) (by linarith)
  have f := le_trans (pow_le_pow_left₀ (by positivity) (upper l b) k) r
  have j := mul_le_mul f (upper a av) (by linarith) (E_pos g (by linarith)).le
  exact le_trans j (le_trans (super g e (z.trans h)) (mono (add_nonneg g e) z h))
theorem interpolate_error (l : 0 ≤ v) (b : v ≤ 1) (p : 0 ≤ u) (q : u ≤ 1)
    (a : 0 ≤ x) (bound : ((k:ℚ)+u)*w v + err v+x ≤ t) (h : t ≤ 4) :
    lift v k u * (1+x) ≤ E t := by
  have z : 0 ≤ ((k:ℚ)+u)*w v + err v := by
    have := w_pos l
    unfold err;positivity
  have r := interpolate l b p q (k:=k) le_rfl (by linarith)
  have f := mul_le_mul r (tangent a (by linarith)) (by linarith) (E_pos z (by linarith)).le
  exact le_trans f (le_trans (super z a (bound.trans h)) (mono (add_nonneg z a) bound h))
end Envelope
end

section
namespace Envelope
variable {x y t b v u : ℚ} {n k : ℕ}
theorem bin_upper (l : 0 ≤ x) (n : ℕ) :
    (1+x)^n*(1-(n:ℚ)*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have p : 0 ≤ (1+x)^n * ((n:ℚ)+1)*x^2 := by positivity
    linarith only [ih,p]
def C : ℚ := 1001/1000
theorem jumpR (a : 0 ≤ b) (p : 0 ≤ t) (h : b+t ≤ 4) (q : t ≤ 1/10) :
    R (b+t) ≤ R b * (1+C*t/256) := by
  rw [R,R,div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) (by linarith)]
  have g : 0 ≤ (512-(b+t))*(512+b)*C-262144 := by
    unfold C
    linarith only [q,mul_le_mul (show b ≤ 4 by linarith) h (by linarith) (by norm_num)]
  linarith only [mul_nonneg p g]
theorem jumpE (a : 0 ≤ b) (p : 0 ≤ t) (h : b+t ≤ 4) (q : t ≤ 1/10) :
    E (b+t)*(1-C*t) ≤ E b := by
  have f : 0 ≤ C*t/256 := by unfold C;positivity
  have z : 0 ≤ 1-C*t := by unfold C;linarith
  have g := pow_le_pow_left₀ (R_pos (add_nonneg a p) h).le (jumpR a p h q) 256
  rw [mul_pow] at g
  have k := bin_upper f 256
  rw [show (1-((256:ℕ):ℚ)*(C*t/256))=1-C*t by norm_num;ring] at k
  unfold E
  exact le_trans (mul_le_mul_of_nonneg_right g z)
    (by rw [mul_assoc];exact mul_le_of_le_one_right (E_pos a (by linarith)).le k)
theorem at_one : E 1 ≤ (300000000/100000003)*(4531/5000) := by norm_num [E,R]
theorem at_gamma : E (5493/5000) ≤ 300000000/100000003 := by norm_num [E,R]
theorem at_62 : E (31/50) ≤ (300000000/100000003)*(31/50) := by norm_num [E,R]
theorem at_40 : E (2/5) ≤ (300000000/100000003)*(4973/10000) := by norm_num [E,R]
end Envelope
end

section
namespace Envelope
variable {x y t b v u : ℚ} {n k : ℕ}
theorem envelope_crit (l : 0 < v) (b : v ≤ 1/4) (p : 0 ≤ u) (q : u ≤ 1)
    (cut : (k:ℚ)+u = (5493/5000)*(1/v + 1/2)) :
    lift v k u ≤ (300000000/100000003)*(1+23/100*v^2) := by
  let t := 217/1000*v^2
  have n : 0 ≤ t := by unfold t;positivity
  have v2 : v^2 ≤ 1/16 := by nlinarith
  have z : ((k:ℚ)+u)*w v + err v ≤ 5493/5000+t := by
    rw [cut,mul_assoc,w_half l]
    have g : v^2/(12*(1+v)) ≤ v^2/12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [pow_nonneg l.le 3]
    unfold t
    linarith only [g,err_le l.le,sq_nonneg v]
  have h : t ≤ 1/10 := by unfold t;linarith
  have f := interpolate l.le (by linarith) p q z (by linarith)
  have a := jumpE (show (0:ℚ) ≤ 5493/5000 by norm_num) n (by linarith) h
  apply le_trans f
  apply le_of_mul_le_mul_right _ (show 0 < 1-C*t by unfold C;linarith)
  have g : 300000000/100000003 ≤ (300000000/100000003)*(1+23/100*v^2)*(1-C*t) := by
    unfold C t
    linarith only [sq_nonneg v,mul_nonneg (sq_nonneg v) (sub_nonneg.mpr v2)]
  exact a.trans (at_gamma.trans g)
theorem power_long (l : 0 < v) (b : v ≤ 1/40) (p : 0 ≤ u) (q : u ≤ 1)
    (cut : (k:ℚ)+u = 1/v + 1) :
    lift v k u * (1+v^2/6) ≤ ((300000000/100000003)*(4531/5000))*(1+511/1000*v) := by
  let t := 504/1000*v
  have n : 0 ≤ t := by unfold t;positivity
  have h : t ≤ 1/10 := by unfold t;linarith
  have z : ((k:ℚ)+u)*w v + err v + v^2/6 ≤ 1+t := by
    rw [cut,w_one l]
    have g : 4*v^2/25 ≤ v^2/(3*(2+v)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [sq_nonneg v,mul_nonneg (sq_nonneg v) (sub_nonneg.mpr b)]
    unfold t
    linarith only [g,err_le l.le,mul_nonneg l.le (sub_nonneg.mpr b),l]
  have f := interpolate_error l.le (by linarith) p q (by positivity) z (by linarith)
  have a := jumpE (show (0:ℚ) ≤ 1 by norm_num) n (by linarith) h
  apply le_trans f
  apply le_of_mul_le_mul_right _ (show 0 < 1-C*t by unfold C;linarith)
  have g : ((300000000:ℚ)/100000003)*(4531/5000) ≤ (300000000/100000003)*(4531/5000)*(1+511/1000*v)*(1-C*t) := by
    unfold C t
    linarith only [l,mul_nonneg l.le (sub_nonneg.mpr b)]
  exact a.trans (at_one.trans g)
theorem ideal (l : 0 < v) (b : v ≤ 1) {a z : ℚ} (p : 0 ≤ u) (q : u ≤ 1)
    (positive : 0 ≤ a) (limit : a ≤ 4) (t : 0 ≤ a/2-z)
    (m : a*v*2/12+v/4 ≤ 2*(a/2-z)) (cut : (k:ℚ)+u = a*(1/v)+z) :
    lift v k u ≤ E a := by
  apply interpolate l.le b p q _ limit
  have g : a*v^2/(12*(1+v))+err v ≤ (a/2-z)*(2*v/(2+v)) := by
    unfold err
    field_simp
    linarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ 12*(1+v) by positivity),
      mul_nonneg positive (sq_nonneg v)]
  have r := mul_le_mul_of_nonneg_left (w_lo l.le) t
  rw [cut]
  have p := congrArg (fun x => a*x) (w_half l)
  rw [mul_add a 1,← mul_div_assoc a] at p
  linarith only [g,r,p]
end Envelope
end

section
namespace Envelope
variable {x y t b v u : ℚ} {n k : ℕ}
theorem power62 (l : 0 < v) (b : v ≤ 1) (p : 0 ≤ u) (q : u ≤ 1)
    (cut : (k:ℚ)+u = 31/50*(1/v)+59/250) :
    lift v k u ≤ (300000000/100000003)*(31/50) := by
  rcases k with _|k
  · rw [Nat.cast_zero,zero_add] at cut
    rw [lift,pow_zero,one_mul,cut]
    field_simp
    linarith
  rcases k with _|k
  · rw [Nat.cast_succ,Nat.cast_zero,zero_add] at cut
    rw [lift,pow_one]
    rw [show u = 31/50*(1/v)+59/250-1 by linarith only [cut]]
    rw [show (31/50*(1/v)+59/250-1)*v = 31/50+(59/250-1)*v by field_simp;ring]
    linarith only [sq_nonneg (v-107/191)]
  have g : (2:ℚ) ≤ 31/50*(1/v)+59/250 := by rw [← cut,Nat.cast_succ,Nat.cast_succ];linarith
  field_simp at g
  exact le_trans (ideal l b p q (by norm_num) (by norm_num) (by norm_num)
    (by linarith) cut) at_62
theorem power40 (l : 0 < v) (b : v ≤ 1) (p : 0 ≤ u) (q : u ≤ 1)
    (cut : (k:ℚ)+u = 2/5*(1/v)+91/1000) :
    lift v k u ≤ (300000000/100000003)*(4973/10000) := by
  rcases k with _|k
  · rw [Nat.cast_zero,zero_add] at cut
    rw [lift,pow_zero,one_mul,cut]
    field_simp
    linarith
  have g : (1:ℚ) ≤ 2/5*(1/v)+91/1000 := by rw [← cut,Nat.cast_succ];linarith
  field_simp at g
  exact le_trans (ideal l b p q (by norm_num) (by norm_num) (by norm_num)
    (by linarith) cut) at_40
end Envelope
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {v : ℚ}
structure Model (d : Word) (x y : ℕ) (v : ℚ) : Prop where
  valid : Valid d x y
  ks : KahnSaks
  pos : 0 < v
  top : v ≤ 1
  rate : A d x y = v*P d x y
  small : P d x y/N d ≤ Estimate.q₀
theorem rev_pos (u : Valid d x y) : 0 < P d x y :=
  lt_of_lt_of_le (adjacent_pos u) (by
    rw [← adjacent_reverse u,vote_count u]
    exact_mod_cast Rank.adjacent_vote d x y)
theorem make_model (ks : KahnSaks) (u : Valid d x y)
    (a : Estimate.rev d x y ≤ Estimate.q₀) : ∃ v, Model d x y v := by
  have g := rev_pos u
  refine ⟨A d x y/P d x y,u,ks,div_pos (adjacent_pos u) g,?_,(div_mul_cancel₀ _ g.ne').symm,?_⟩
  · rw [div_le_iff₀ g,one_mul,← adjacent_reverse u,vote_count u]
    exact_mod_cast Rank.adjacent_vote d x y
  · rw [vote_count u]
    exact a
theorem model (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d) (p : Rank.Parallel d x y) :
    ∃ v, Model d x y v :=
  make_model ks (Valid.of_pair t p) (Estimate.rev_le t q p.1 p.2.1)
def gain (d : Word) (x y : ℕ) : ℚ := Estimate.h d y - Estimate.h d x
def odds (d : Word) (x y : ℕ) : ℚ := P d x y/N d
theorem norm_gain (t : Topological d) (x y : ℕ) :
    gain d x y * N d = (Rank.H d y:ℚ) - Rank.H d x := by
  rw [gain,Estimate.h,Estimate.h,← sub_div,N,div_mul_cancel₀ _ (Estimate.spos t).ne']
theorem norm_odds (t : Topological d) (x y : ℕ) :
    odds d x y * N d = P d x y := div_mul_cancel₀ _ (Estimate.spos t).ne'
theorem inv_odds (p : Valid d x y) : odds d x y = Estimate.rev d x y := by
  rw [odds,vote_count p];rfl
theorem rem_first (u : Valid d x y) :
    rem d x y 0 = gain d x y*N d + M d x y := by
  rw [rem_zero u.t,← total_loss u.swap,norm_gain u.t,← positive_sum u]
  have z (w : Word) : D y x w = -D x y w := by unfold D;ring
  simp only [z,neg_neg]
namespace Model
variable (m : Model d x y v)
include m
theorem ppos : 0 < P d x y := rev_pos m.valid
theorem limit : odds d x y ≤ Estimate.q₀ := m.small
theorem one : rho d x y 1 ≤ A d x y*(1+v) := by
  have b := hazard m.ks m.valid.swap (Nat.zero_le 1)
  have f := tail_step m.valid.t y x 0
  rw [rho_back m.valid,tail_zero m.valid.swap] at b f
  change _ ≤ P d x y * _ at b
  change P d x y = _ at f
  have p := m.ppos
  have k : rho d y x 1 ≥ A d x y*(1-v) := by
    apply le_of_mul_le_mul_left _ p
    have e : tail d y x 1 = P d x y-A d x y := by linarith only [f]
    rw [e] at b
    rw [m.rate] at b ⊢
    linarith only [b]
  linarith only [k,next_bound m.valid]
theorem geom (i : ℕ) : rho d x y i ≤ A d x y * (1+v)^i := by
  induction i with
  | zero => rw [rho_contact m.valid,pow_zero,mul_one]
  | succ i ih =>
    have h := log_rho m.ks m.valid (Nat.zero_le i)
    rw [rho_contact m.valid] at h
    have q := mul_le_mul_of_nonneg_right m.one (rho_nn d x y i)
    have g := le_trans h q
    apply le_of_mul_le_mul_left _ (adjacent_pos m.valid)
    have a : 0 < 1+v := by linarith only [m.pos]
    rw [pow_succ]
    linarith only [g,mul_le_mul_of_nonneg_right ih
      (mul_pos (adjacent_pos m.valid) a).le]
theorem neg_bound : v*M d x y ≤ P d x y := by
  have g := residual m.ks m.valid.swap 0
  rw [rho_back m.valid,rem_zero m.valid.t,tail_zero m.valid.swap,m.rate] at g
  change _ ≤ P d x y^2 at g
  apply le_of_mul_le_mul_left _ m.ppos
  linarith only [g]
theorem tails (k : ℕ) : N d-tail d x y k ≤ P d x y*(1+v)^k := by
  induction k with
  | zero =>
    rw [tail_zero m.valid,pow_zero,mul_one]
    linarith only [partition m.valid]
  | succ i ih =>
    have a := m.geom i
    rw [m.rate] at a
    rw [pow_succ]
    linarith only [a,ih,tail_step m.valid.t x y i]
theorem trunc (k : ℕ) :
    v*(rem d x y k - (gain d x y-(k:ℚ))*N d) ≤ P d x y*(1+v)^k := by
  induction k with
  | zero =>
    rw [rem_first m.valid,Nat.cast_zero,sub_zero,pow_zero,mul_one,add_sub_cancel_left]
    exact m.neg_bound
  | succ i ih =>
    rw [rem_step] at ih
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_left (m.tails i) m.pos.le]
theorem lower (k : ℕ) :
    v*k - odds d x y*(1+v)^k ≤ v*gain d x y := by
  apply le_of_mul_le_mul_right _ (show 0 < N d from Estimate.spos m.valid.t)
  rw [sub_mul,mul_right_comm (odds d x y),norm_odds m.valid.t]
  have a : 0 ≤ rem d x y k := sum_nonneg (fun _ _ => by positivity)
  linarith only [m.trunc k,mul_nonneg m.pos.le a]
end Model
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {v : ℚ}
theorem twice_second (u : Valid d x y) : 2*rho d x y 1 ≤ Q d x y := by
  have g := tail_step u.t x y 0
  rw [rho_contact u,tail_zero u] at g
  linarith only [g,tail_step u.t x y 1,tail_step u.t x y 2,isolated_bound u,tail_nn d x y 3]
theorem positive_moment (u : Valid d x y) : 5*Q d x y/2-2*A d x y ≤ rem d x y 0 := by
  have g := tail_step u.t x y 0
  rw [rho_contact u,tail_zero u] at g
  have h := rem_step d x y 0
  rw [tail_zero u] at h
  have r : 0 ≤ rem d x y 3 := sum_nonneg (fun _ _ => by positivity)
  linarith only [g,tail_step u.t x y 1,h,rem_step d x y 1,rem_step d x y 2,r,twice_second u]
namespace Model
variable (m : Model d x y v)
include m
theorem L_zero : 5*v/2-odds d x y*(1+5*v/2+2*v^2) ≤ v*gain d x y := by
  apply le_of_mul_le_mul_right _ (show 0 < N d from Estimate.spos m.valid.t)
  rw [sub_mul,mul_right_comm (odds d x y),norm_odds m.valid.t]
  have z := positive_moment m.valid
  rw [rem_first m.valid,m.rate,show Q d x y = N d-P d x y by
    linarith only [partition m.valid]] at z
  linarith only [mul_le_mul_of_nonneg_left z m.pos.le,m.neg_bound]
theorem shorter (l : 1/2 ≤ v) :
    2/3-6*Estimate.err+5*(Estimate.q₀-odds d x y) ≤ gain d x y ∧
    1-5*Estimate.err ≤ gain d x y+2*(v*odds d x y) := by
  have h := sub_nonneg.mpr m.limit
  have q : 0 ≤ 1+5*v/2+2*v^2-5*v := by
    linarith only [sq_nonneg (v-5/8)]
  unfold Estimate.q₀ at h
  unfold Estimate.q₀ Estimate.err
  constructor
  · apply le_of_mul_le_mul_left _ m.pos
    linarith only [m.L_zero,mul_nonneg h q,l,m.top,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr m.top)]
  · apply le_of_mul_le_mul_left _ m.pos
    linarith only [m.L_zero,l,h,mul_nonneg h m.pos.le]
theorem mix (k : ℕ) {u : ℚ} (p : 0 ≤ u) (b : u ≤ 1) :
    v*((k:ℚ)+u)-odds d x y*Envelope.lift v k u ≤ v*gain d x y := by
  have g := m.lower (k+1)
  rw [Nat.cast_succ,pow_succ] at g
  unfold Envelope.lift
  linarith only [mul_le_mul_of_nonneg_left g p,
    mul_le_mul_of_nonneg_left (m.lower k) (sub_nonneg.mpr b)]
end Model
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {a b c v u l r : ℚ}
theorem split_real (l : 0 ≤ a) : ∃ k : ℕ, ∃ u : ℚ, 0 ≤ u ∧ u < 1 ∧ (k:ℚ)+u=a := by
  have v := Rat.floor_le a
  have w := Rat.lt_floor_add_one a
  rw [Int.cast_add,Int.cast_one] at w
  have g : -(1:ℤ) < a.floor := by
    exact_mod_cast (show -(1:ℚ) < (a.floor:ℚ) by linarith)
  have f : (a.floor.toNat:ℚ) = (a.floor:ℚ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  exact ⟨_,a-a.floor,sub_nonneg.mpr v,by linarith,show (a.floor.toNat:ℚ)+(a-a.floor)=a by
    rw [f];ring⟩
theorem convex_power (z : 0 ≤ l) (p : l ≤ v) (q : v ≤ r) (n : ℕ) :
    (r-l)*v^n ≤ (r-v)*l^n+(v-l)*r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have g := mul_nonneg (mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q))
      (sub_nonneg.mpr (pow_le_pow_left₀ z (p.trans q) n))
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih (z.trans p),g]
def floorK (k : ℕ) (v : ℚ) : ℚ := v*k-(1+v)^k*Estimate.q₀
theorem piece (k : ℕ) (z : 0 ≤ l) (p : l ≤ v) (q : v ≤ r)
    (h : a*l+b ≤ floorK k l) (g : a*r+b ≤ floorK k r) :
    a*v+b ≤ floorK k v := by
  rcases (p.trans q).eq_or_lt with e|e
  · have t : v=l := by linarith
    rwa [t]
  have w := convex_power (show 0 ≤ 1+l by linarith) (add_le_add_right p 1)
    (add_le_add_right q 1) k
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  unfold floorK Estimate.q₀ at h g ⊢
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr q),
    mul_le_mul_of_nonneg_left g (sub_nonneg.mpr p),w]
theorem pow_min (p : 0 ≤ v) (k : ℕ) : 1+(k:ℚ)*v ≤ (1+v)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+v by positivity),
      show 0 ≤ (k:ℚ)*v^2 by positivity]
namespace Model
variable (m : Model d x y v)
include m
theorem kink (k : ℕ) (z : 0 ≤ l) (p : l ≤ v) (q : v ≤ r)
    (h : a*l+b ≤ floorK k l) (g : a*r+b ≤ floorK k r) :
    a*v+b ≤ v*gain d x y := by
  have t := piece k z p q h g
  have f := mul_le_mul_of_nonneg_right m.limit
    (pow_nonneg (show 0 ≤ 1+v by linarith only [m.pos]) k)
  unfold floorK at t
  linarith only [t,m.lower k,f]
def rebate (v : ℚ) (d : Word) (x y : ℕ) := 5*v*(Estimate.q₀-odds d x y)
theorem improved (k : ℕ) (b : 3 ≤ k) (p : v ≤ 1/2) :
    floorK k v + rebate v d x y ≤ v*gain d x y := by
  have q : (3:ℚ) ≤ k := by exact_mod_cast b
  have f : 5*v ≤ (1+v)^k := by
    linarith only [p,mul_le_mul_of_nonneg_right q m.pos.le,pow_min m.pos.le k]
  unfold floorK rebate
  linarith only [m.lower k,mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr m.limit)]
theorem far_lower (b : v ≤ 1/4) :
    49/100*v+493/5000 + rebate v d x y ≤ v*gain d x y := by
  have p := m.pos
  obtain ⟨k,u,l,q,e⟩ := split_real (show (0:ℚ) ≤ 5493/5000*(1/v+1/2) by positivity)
  have h := Envelope.envelope_crit p b l q.le e
  have t : (3:ℚ) ≤ k := by
    have r : 4 ≤ 1/v := (le_div_iff₀ p).mpr (by linarith)
    linarith
  have f : 5*v ≤ Envelope.lift v k u := by
    have g : 5*v ≤ (1+v)^k := by
      linarith only [b,mul_le_mul_of_nonneg_right t p.le,pow_min p.le k]
    apply le_trans g
    apply le_mul_of_one_le_right (by positivity)
    linarith only [mul_nonneg l p.le]
  have g := m.mix k l q.le
  rw [e,show v*(5493/5000*(1/v+1/2))=5493/5000*(1+v/2) by field_simp] at g
  unfold rebate
  have t := mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr m.limit)
  unfold Estimate.q₀ at t ⊢
  linarith only [g,h,t,
    mul_nonneg p.le (sub_nonneg.mpr b),p]
end Model
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {v : ℚ}
namespace Model
variable (m : Model d x y v)
include m
theorem long_line (h : v ≤ 1/2) :
    49/100*v+493/5000 + rebate v d x y ≤ v*gain d x y := by
  rcases le_total v (1/4) with l|l
  · exact m.far_lower l
  rcases le_total v (1/3) with p|p
  · apply le_trans _ (m.improved 5 (by decide) h)
    exact add_le_add_left (piece 5 (by norm_num) l p
      (by norm_num [floorK,Estimate.q₀]) (by norm_num [floorK,Estimate.q₀])) _
  rcases le_total v (4/9) with q|q
  · apply le_trans _ (m.improved 4 (by decide) h)
    exact add_le_add_left (piece 4 (by norm_num) p q
      (by norm_num [floorK,Estimate.q₀]) (by norm_num [floorK,Estimate.q₀])) _
  apply le_trans _ (m.improved 3 (by decide) h)
  exact add_le_add_left (piece 3 (by norm_num) q h
    (by norm_num [floorK,Estimate.q₀]) (by norm_num [floorK,Estimate.q₀])) _
theorem coupon :
    2/3-6*Estimate.err+5*(Estimate.q₀-odds d x y) ≤ gain d x y ∧
    1-5*Estimate.err ≤ gain d x y+2*(v*odds d x y) := by
  rcases le_total (1/2) v with l|l
  · exact m.shorter l
  have g := m.long_line l
  unfold rebate at g
  constructor
  · apply le_of_mul_le_mul_left _ m.pos
    unfold Estimate.err
    linarith only [g,l,m.pos]
  · apply le_of_mul_le_mul_left _ m.pos
    have h : 0 ≤ 5*v-2*v^2 := by
      linarith only [mul_nonneg m.pos.le (sub_nonneg.mpr l),m.pos]
    have a := mul_nonneg h (sub_nonneg.mpr m.limit)
    unfold Estimate.q₀ at g a
    unfold Estimate.err
    linarith only [g,a,sq_nonneg (v-153/400),m.pos]
theorem slope : 7/3-Estimate.err-5*odds d x y ≤ gain d x y := by linarith only [m.coupon.1,Estimate.qdef]
theorem two_thirds : 2/3-6*Estimate.err ≤ gain d x y := by linarith only [m.coupon.1,m.limit]
theorem near73 (l : 4/9 ≤ v) (q : v ≤ 4/7) : 73/100 ≤ gain d x y := by
  apply le_of_mul_le_mul_left _ m.pos
  have h := m.kink (a:=73/100) (b:=0) 3 (by norm_num) l q
    (by norm_num [floorK,Estimate.q₀]) (by norm_num [floorK,Estimate.q₀])
  linarith only [h]
theorem line : 49/100 + (493/5000)*(1/v) ≤ gain d x y := by
  apply le_of_mul_le_mul_left _ m.pos
  rw [show v*(49/100+493/5000*(1/v))=49/100*v+493/5000 by field_simp [m.pos.ne']]
  rcases le_total v (1/2) with l|l
  · have g := m.long_line l
    unfold rebate at g
    linarith only [g,mul_nonneg m.pos.le (sub_nonneg.mpr m.limit)]
  rcases le_total v (4/7) with q|q
  · exact le_trans (by linarith only [l])
      (mul_le_mul_of_nonneg_left (m.near73 (by linarith) q) m.pos.le)
  have a := m.two_thirds
  unfold Estimate.err at a
  linarith only [q,mul_le_mul_of_nonneg_left a m.pos.le]
theorem line73 (l : v ≤ 4/7) : 73/100 ≤ gain d x y := by
  rcases le_total (4/9) v with p|p
  · exact m.near73 p l
  rcases le_total (1/3) v with q|q
  · apply le_of_mul_le_mul_left _ m.pos
    have h := m.kink (a:=73/100) (b:=0) 4 (by norm_num) q p
      (by norm_num [floorK,Estimate.q₀]) (by norm_num [floorK,Estimate.q₀])
    linarith only [h]
  have h : 3 ≤ 1/v := (le_div_iff₀ m.pos).mpr (by linarith)
  linarith only [h,m.line]
theorem line77 (l : v ≤ 5/12) : 77/100 ≤ gain d x y := by
  rcases le_total (1/3) v with q|q
  · apply le_of_mul_le_mul_left _ m.pos
    have h := m.kink (a:=77/100) (b:=0) 4 (by norm_num) q l
      (by norm_num [floorK,Estimate.q₀]) (by norm_num [floorK,Estimate.q₀])
    linarith only [h]
  have h : 3 ≤ 1/v := (le_div_iff₀ m.pos).mpr (by linarith)
  linarith only [h,m.line]
end Model
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
theorem wait_low (t : Topological d) (_a : x < d.length) : 1 ≤ Estimate.wait d x := by
  have g : Rank.N d ≤ Rank.W d x := by
    unfold Rank.W Rank.H Rank.M Rank.N
    rw [← Insert.Census.total_sub]
    apply total_ge
    intro w m
    have q : lo d x w ≤ w.idxOf x := (last_le (orders_ok m).1).mpr
      (fun _ _ h => Rank.prior t h m)
    change 1 ≤ pos w x - (lo d x w:Int)
    unfold pos;omega
  rw [Estimate.wait_ratio,le_div_iff₀ (Estimate.spos t),one_mul,Estimate.size]
  exact_mod_cast g
theorem late_comparable (t : Topological d) (p : down d y x = true) :
    Estimate.wait d y ≤ gain d x y := by
  have g : Rank.H d x ≤ Rank.M d (d.getD y 0) := by
    apply total_le
    intro w m
    have a := (down_small t p).2
    have h := every_index m (a.trans (down_small t p).1)
    have z := member_last (orders_ok m).1 h p
    change pos w x ≤ (lo d y w:Int)
    unfold pos lo
    omega
  have v : Estimate.h d x ≤ Estimate.mark d (d.getD y 0) :=
    div_le_div_of_nonneg_right (by exact_mod_cast g) (Estimate.spos t).le
  rw [Estimate.wait,gain]
  exact sub_le_sub_left v _
theorem early_comparable (t : Topological d) (p : down d y x = true) :
    Estimate.wait d x ≤ gain d x y := (Estimate.stronger t p).2
theorem gap_adj (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d)
    (l : x < y) (a : y < d.length) : 2/3-6*Estimate.err ≤ gain d x y := by
  cases b : down d y x with
  | true => exact le_trans (by norm_num [Estimate.err]) (Estimate.stronger t b).1
  | false =>
    obtain ⟨_,m⟩ := model ks t q ⟨l,a,b⟩
    exact m.two_thirds
theorem gap_many (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d)
    (l : x ≤ y) (a : y < d.length) : (2/3-6*Estimate.err)*((y:ℚ)-x) ≤ gain d x y := by
  induction y, l using Nat.le_induction with
  | base => simp [gain]
  | succ i e ih =>
    have g := gap_adj ks t q (Nat.lt_succ_self i) a
    have v := ih (by omega)
    unfold gain at *
    rw [Nat.cast_succ]
    linarith
theorem slope (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d) (p : Rank.Parallel d x y) :
    7/3-Estimate.err-5*Estimate.rev d x y ≤ Estimate.h d y-Estimate.h d x := by
  obtain ⟨_,m⟩ := model ks t q p
  rw [← inv_odds m.valid]
  exact m.slope
end Gaps
end
end

section
noncomputable section
namespace Gaps
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {x y i j k : ℕ}
variable {v lam G c u α β : ℚ}
structure Offer (d : Word) (x y : ℕ) (lam G : ℚ) : Prop where
  nn : 0 ≤ lam
  ceiling : G ≤ lam*Estimate.wait d x
  shift : ∀ k : ℕ, G*N d ≤ N d-tail d x y k+lam*rem d x y k
namespace Offer
variable (h : Offer d x y lam G) (m : Model d x y v)
include h m
theorem point (k : ℕ) :
    v*(G-lam*gain d x y) ≤ (v+lam)*(1+v)^k*Estimate.q₀-v*lam*k := by
  apply le_of_mul_le_mul_right _ (show 0<N d from Estimate.spos m.valid.t)
  have f : 0 < 1+v := by linarith only [m.pos]
  have r := (div_le_iff₀ (show 0<N d from Estimate.spos m.valid.t)).mp m.small
  linarith only [mul_le_mul_of_nonneg_left (h.shift k) m.pos.le,
    mul_le_mul_of_nonneg_left (m.tails k) m.pos.le,
    mul_le_mul_of_nonneg_left (m.trunc k) h.nn,
    mul_le_mul_of_nonneg_left r (mul_pos (add_pos_of_pos_of_nonneg m.pos h.nn)
      (pow_pos f k)).le]
theorem blend (l : 0 ≤ u) (b : u ≤ 1) (k : ℕ) (r : Envelope.lift v k u ≤ (300000000/100000003)*c) :
    G-lam*gain d x y ≤ c+lam*(c*(1/v)-(k+u)) := by
  apply le_of_mul_le_mul_left _ m.pos
  have a : v*(c+lam*(c*(1/v)-((k:ℚ)+u)))=(v+lam)*c-v*lam*(k+u) := by
    field_simp [m.pos.ne']; ring
  rw [a]
  have z := h.point m (k+1)
  rw [pow_succ,Nat.cast_succ] at z
  unfold Envelope.lift at r
  have hz := h.point m k
  unfold Estimate.q₀ at z hz
  linarith only [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr b),
    mul_le_mul_of_nonneg_left z l,
    mul_le_mul_of_nonneg_left r (add_pos_of_pos_of_nonneg m.pos h.nn).le]
theorem at_real (l : 0 ≤ α) (b : 0 ≤ β)
    (r : ∀ {k : ℕ} {u : ℚ}, 0 ≤ u → u ≤ 1 → (k:ℚ)+u=α*(1/v)+β →
      Envelope.lift v k u ≤ (300000000/100000003)*c) :
    G-lam*gain d x y ≤ c+lam*((c-α)*(1/v)-β) := by
  obtain ⟨k,u,p,q,s⟩ := split_real (add_nonneg
    (mul_nonneg l (one_div_pos.mpr m.pos).le) b)
  have g := h.blend m p q.le k (r p q.le s)
  rw [s] at g
  linarith only [g]
theorem first : G-lam*gain d x y ≤ 31/50-lam*(59/250) := by
  have z := h.at_real m (α:=31/50) (β:=59/250) (c:=31/50)
    (by norm_num) (by norm_num) (fun p q s => Envelope.power62 m.pos m.top p q s)
  linarith only [z]
theorem second :
    G-lam*gain d x y ≤ 251/1000+lam*(497/1000*Estimate.wait d x-289/1000) := by
  have z := h.at_real m (α:=2/5) (β:=91/1000) (c:=4973/10000)
    (by norm_num) (by norm_num) (fun p q s => Envelope.power40 m.pos m.top p q s)
  have w := wait_low m.valid.t m.valid.px
  linarith only [z,h.ceiling,h.nn,mul_le_mul_of_nonneg_left m.line h.nn,
    mul_le_mul_of_nonneg_left w h.nn]
theorem third :
    G-lam*gain d x y ≤ 77/1000+lam*(772/1000*Estimate.wait d x-378/1000) := by
  have z := h.blend m (u:=0) (by norm_num) (by norm_num) 0 (c:=100000003/300000000)
    (by norm_num [Envelope.lift])
  rw [Nat.cast_zero] at z
  have w := wait_low m.valid.t m.valid.px
  linarith only [z,h.ceiling,h.nn,mul_le_mul_of_nonneg_left m.line h.nn,
    mul_le_mul_of_nonneg_left w h.nn]
end Offer
end Gaps
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot
variable {s c K v z t : ℚ}
structure Tangent (s c : ℚ) : Prop where
  pos : 0 < s
  half : s ≤ 1/2
  floor : 0 ≤ c
  cap : c ≤ 1/6
  small : c ≤ s
  cube : 8*s^3 ≤ 9*(s-c)^2
def sq (t : ℚ) := max t 0 ^ 2
def cb (t : ℚ) := max t 0 ^ 3
theorem sq_flip (t : ℚ) : sq t + sq (-t) = t^2 := by
  rcases le_total t 0 with h|h
  · rw [sq,sq,max_eq_right h,max_eq_left (by linarith)]; ring
  · rw [sq,sq,max_eq_left h,max_eq_right (by linarith)]; ring
theorem cb_flip (t : ℚ) : cb t - cb (-t) = t^3 := by
  rcases le_total t 0 with h|h
  · rw [cb,cb,max_eq_right h,max_eq_left (by linarith)]; ring
  · rw [cb,cb,max_eq_left h,max_eq_right (by linarith)]; ring
theorem quad_pos (p : 0 ≤ s) (h : 0 ≤ K) (l : 0 ≤ t) :
    4*K*((1-s)*s*K-s*t) ≤ sq (K-t) - sq (-K-t) := by
  rw [sq,sq,max_eq_right (show -K-t ≤ 0 by linarith)]
  rcases le_total t K with a|a
  · rw [max_eq_left (by linarith)]
    linarith only [sq_nonneg ((1-2*s)*K-t)]
  · rw [max_eq_right (by linarith)]
    linarith only [mul_nonneg (mul_nonneg h p) (sub_nonneg.mpr a),sq_nonneg (s*K)]
theorem quad (p : 0 ≤ s) (q : s ≤ 1/2) (h : 0 ≤ K) (t : ℚ) :
    4*K*((1-s)*s*K-s*t) ≤ sq (K-t) - sq (-K-t) := by
  rcases le_total 0 t with l|l
  · exact quad_pos p h l
  have g := quad_pos p h (neg_nonneg.mpr l)
  rw [show K- -t = -(-K-t) by ring, show -K- -t = -(K-t) by ring] at g
  linarith only [g,sq_flip (-K-t),sq_flip (K-t),
    mul_nonneg (mul_nonneg h (neg_nonneg.mpr l)) (sub_nonneg.mpr q)]
theorem tangency (a : Tangent s c) (h : 0 ≤ K) (p : 0 ≤ z) :
    6*K^2*(s*z-(s-c)*K) ≤ z^3 := by
  rcases le_total (s*z) ((s-c)*K) with l|l
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr l)) (by positivity)
  have f := mul_le_mul_of_nonneg_right a.cube
    (mul_nonneg (sq_nonneg K) (sub_nonneg.mpr l))
  have g := mul_nonneg (sq_nonneg (2*s*z-3*(s-c)*K))
    (add_nonneg (mul_nonneg a.pos.le p)
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 3) (sub_nonneg.mpr a.small)) h))
  apply le_of_mul_le_mul_left _ (pow_pos a.pos 3)
  linarith only [f,g]
theorem cubic (a : Tangent s c) (h : 0 ≤ K) (t : ℚ) :
    6*K^2*(c*K-s*t) ≤ cb (K-t) := by
  have q := tangency a h (le_max_right (K-t) 0)
  rw [cb]
  linarith only [q,mul_le_mul_of_nonneg_left (le_max_left (K-t) 0)
      (mul_nonneg (sq_nonneg K) a.pos.le)]
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot
variable {s c K v z t : ℚ}
theorem scale (l : 0 ≤ v) (r : v ≤ K) (h : 0 < K) (p : 0 ≤ t) :
    K^2*cb (v-t) ≤ v^2*cb (K-t) := by
  let z := max (K-t) 0
  have n : 0 ≤ z := le_max_right _ _
  have g : K*max (v-t) 0 ≤ v*z := by
    rcases le_total t v with b|b
    · rw [max_eq_left (sub_nonneg.mpr b)]
      linarith only [mul_le_mul_of_nonneg_right r p,
        mul_le_mul_of_nonneg_left (show K-t ≤ z from le_max_left _ _) l]
    · rw [max_eq_right (sub_nonpos.mpr b),mul_zero]
      exact mul_nonneg l n
  have b := pow_le_pow_left₀ (mul_nonneg h.le (le_max_right _ _)) g 3
  apply le_of_mul_le_mul_left _ h
  change _ ≤ K*(v^2*z^3)
  rw [cb]
  linarith only [b,mul_le_mul_of_nonneg_right r (mul_nonneg (sq_nonneg v) (pow_nonneg n 3))]
def corners (K v t : ℚ) := cb (K-t) + cb (-K-t) - cb (v-t) - cb (-v-t)
theorem rectangle_pos (a : Tangent s c) (l : 0 ≤ v) (r : v ≤ K)
    (h : 0 < K) (p : 0 ≤ t) :
    6*(K^2-v^2)*(c*K-s*t) ≤ corners K v t := by
  have g := mul_le_mul_of_nonneg_left (cubic a h.le t)
    (sub_nonneg.mpr (pow_le_pow_left₀ l r 2))
  have z : cb (-K-t) = 0 := by rw [cb,max_eq_right (by linarith)];norm_num
  have u : cb (-v-t) = 0 := by rw [cb,max_eq_right (by linarith)];norm_num
  rw [corners,z,u]
  apply le_of_mul_le_mul_left _ (pow_pos h 2)
  linarith only [g,scale l r h p]
theorem rectangle_half (a : Tangent s c) (l : -K ≤ v) (r : v ≤ K)
    (h : 0 < K) (p : 0 ≤ t) :
    6*(K^2-v^2)*(c*K-s*t) ≤ corners K v t := by
  rcases le_total 0 v with b|b
  · exact rectangle_pos a b r h p
  have g := rectangle_pos a (neg_nonneg.mpr b) (by linarith : -v ≤ K) h p
  unfold corners at *
  rw [neg_neg] at g
  linarith only [g]
theorem rectangle (a : Tangent s c) (l : -K ≤ v) (r : v ≤ K)
    (h : 0 < K) (t : ℚ) :
    6*(K^2-v^2)*(c*K-s*t) ≤ corners K v t := by
  rcases le_total 0 t with p|p
  · exact rectangle_half a l r h p
  have g := rectangle_half a l r h (neg_nonneg.mpr p)
  unfold corners at *
  rw [show K- -t = -(-K-t) by ring, show -K- -t = -(K-t) by ring,
      show v- -t = -(-v-t) by ring, show -v- -t = -(v-t) by ring] at g
  have a0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr r) (show 0 ≤ K+v by linarith))
    (mul_nonneg (neg_nonneg.mpr p) (sub_nonneg.mpr a.half))
  linarith only [a0,g,cb_flip (K-t),cb_flip (-K-t),cb_flip (v-t),cb_flip (-v-t)]
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot
variable {s c K v z t : ℚ}
variable {a b : ℕ}
def lin (s t : ℚ) := (sq (t+1/2)-sq (t-1/2))/2-s*t
def rect (s t : ℚ) := (cb (t+1)-2*cb t+cb (t-1))/6-s*t
theorem telescope (h : a ≤ b) (F : ℕ → ℚ) :
    (∑ i ∈ Icc a b, (F (i+1)-F i)) = F (b+1)-F a := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b l ih =>
    have e : Icc a (b+1) = insert (b+1) (Icc a b) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    rw [e,sum_insert (by simp),ih]
    ring
abbrev length (a b : ℕ) := (#(Icc a b):ℚ)
abbrev center (a b : ℕ) := ((a:ℚ)+b)/2
theorem len (h : a ≤ b) : length a b = (b:ℚ)+1-a := by
  rw [length,Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
theorem lin_core (p : 0 ≤ s) (q : s ≤ 1/2) (_h : a ≤ b) (z : ℚ)
    (F : ℕ → ℚ) (u : ∑ i ∈ Icc a b, F i = length a b*z)
    (f : ∑ i ∈ Icc a b, (sq (F i+1/2)-sq (F i-1/2)) =
        sq (z+length a b/2)-sq (z-length a b/2)) :
    (1-s)*s*length a b^2/2 ≤ ∑ i ∈ Icc a b, lin s (F i) := by
  have v := quad p q (show 0 ≤ length a b/2 by unfold length; positivity) (-z)
  rw [show length a b/2- -z = z+length a b/2 by ring,
      show -(length a b/2)- -z = z-length a b/2 by ring] at v
  unfold lin
  rw [sum_sub_distrib,← sum_div,← mul_sum,u,f]
  linarith only [v]
theorem lin_add (p : 0 ≤ s) (q : s ≤ 1/2) (h : a ≤ b) (z : ℚ) :
    (1-s)*s*length a b^2/2 ≤ ∑ i ∈ Icc a b, lin s (i+z) := by
  apply lin_core p q h (center a b+z)
  · rw [sum_add_distrib,sum_const,nsmul_eq_mul,center,length]
    linarith only [Gaps.endpoints a b]
  · have g := telescope h (fun i => sq (i+z-1/2))
    simp only [Nat.cast_add,Nat.cast_one,show ∀ i:ℕ, ((i:ℚ)+1+z-1/2) = i+z+1/2 by
      intro i; ring] at g
    rw [g,center,len h]
    congr 2 <;> ring
theorem lin_sub (p : 0 ≤ s) (q : s ≤ 1/2) (h : a ≤ b) (z : ℚ) :
    (1-s)*s*length a b^2/2 ≤ ∑ i ∈ Icc a b, lin s (z-i) := by
  apply lin_core p q h (z-center a b)
  · rw [sum_sub_distrib,sum_const,nsmul_eq_mul,center,length]
    linarith only [Gaps.endpoints a b]
  · have g := telescope h (fun i => -sq (z-i+1/2))
    simp only [Nat.cast_add,Nat.cast_one,show ∀ i:ℕ, (z-((i:ℚ)+1)+1/2) = z-i-1/2 by
      intro i; ring,neg_sub_neg] at g
    rw [g,center,len h]
    congr 2 <;> ring
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot
variable {s c K v z t : ℚ}
variable {a b p q : ℕ}
theorem corner_sum (m : a ≤ b) (n : p ≤ q) (F : ℕ → ℕ → ℚ) :
    (∑ i ∈ Icc a b, ∑ j ∈ Icc p q,
      (F i (j+1)-F i j-(F (i+1) (j+1)-F (i+1) j))) =
      F a (q+1) + F (b+1) p - F a p - F (b+1) (q+1) := by
  simp only [sum_sub_distrib (f:=fun j => F _ (j+1)-F _ j)
    (g:=fun j => F (_+1) (j+1)-F (_+1) j),telescope n]
  have v := telescope m (fun i => -(F i (q+1)-F i p))
  simp only [neg_sub_neg] at v
  rw [v]
  ring
def diff2 (x : ℚ) := cb (x+1)-2*cb x+cb (x-1)
def K0 (a b p q : ℕ) := (length a b+length p q)/2
def V0 (a b p q : ℕ) := (length a b-length p q)/2
theorem box_sum (m : a ≤ b) (n : p ≤ q) (z : ℚ) :
    (∑ i ∈ Icc a b, ∑ j ∈ Icc p q, diff2 ((j:ℚ)-i+z)) =
      corners (K0 a b p q) (V0 a b p q) (center a b-center p q-z) := by
  have g := corner_sum m n (fun i j => cb (j-i+z))
  simp only [Nat.cast_add,Nat.cast_one] at g
  trans (cb ((q:ℚ)+1-a+z) + cb ((p:ℚ)-((b:ℚ)+1)+z) - cb ((p:ℚ)-a+z)
    - cb ((q:ℚ)+1-((b:ℚ)+1)+z))
  · rw [← g]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [diff2,show (j:ℚ)+1-i+z=j-i+z+1 by ring,
      show (j:ℚ)+1-((i:ℚ)+1)+z=j-i+z by ring, show (j:ℚ)-((i:ℚ)+1)+z=j-i+z-1 by ring]
    ring
  · rw [corners,K0,V0,center,center,len m,len n]
    ring_nf
theorem drift (a b p q : ℕ) (z : ℚ) :
    (∑ i ∈ Icc a b, ∑ j ∈ Icc p q, ((j:ℚ)-i+z)) =
      -(length a b*length p q)*(center a b-center p q-z) := by
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    length,center]
  linarith only [congrArg (fun y : ℚ => (#(Icc p q):ℚ)*y) (Gaps.endpoints a b),
    congrArg (fun y : ℚ => (#(Icc a b):ℚ)*y) (Gaps.endpoints p q)]
theorem box (h : Tangent s c) (m : a ≤ b) (n : p ≤ q) (z : ℚ) :
    c*Gaps.squareMass (Icc a b) (Icc p q) ≤
      ∑ i ∈ Icc a b, ∑ j ∈ Icc p q, rect s ((j:ℚ)-i+z) := by
  have l : 0 < length a b := by rw [len m];linarith [(show (a:ℚ) ≤ b by exact_mod_cast m)]
  have r : 0 < length p q := by rw [len n];linarith [(show (p:ℚ) ≤ q by exact_mod_cast n)]
  have g := rectangle (K:=K0 a b p q) (v:=V0 a b p q) h
    (by unfold K0 V0; linarith) (by unfold K0 V0; linarith)
    (by unfold K0; positivity) (center a b-center p q-z)
  rw [show K0 a b p q ^ 2-V0 a b p q ^ 2=length a b*length p q by unfold K0 V0;ring] at g
  change _ ≤ ∑ i ∈ Icc a b, ∑ j ∈ Icc p q, (diff2 ((j:ℚ)-i+z)/6-s*(j-i+z))
  simp only [sum_sub_distrib (f:=fun _ => diff2 _ / 6) (g:=fun _ => s*_),
    ← sum_div,← mul_sum]
  rw [sum_sub_distrib,← sum_div,← mul_sum,box_sum m n,drift]
  change c * (length a b * length p q * K0 a b p q) ≤ _
  linarith only [g]
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot
variable {s c K v z t : ℚ}
variable {u : ℚ} {i j k : ℕ}
def phi (s t : ℚ) := max t 0 - s*t
def sa (u : ℚ) := sq (1/2-u)/2
def sb (u : ℚ) := sq (u-1/2)/2
def ca (u : ℚ) := (1-u)^3/6
def cb1 (u : ℚ) := u^3/6
def Fees (s a b : ℚ) (F : ℚ → ℚ) : Prop :=
  (∀ t, t ≤ -1 → F t = phi s t) ∧ (∀ t, 1 ≤ t → F t = phi s t) ∧
  F (-u) = phi s (-u) + a ∧ F (1-u) = phi s (1-u) + b
theorem lin_fees (p : 0 ≤ u) (q : u ≤ 1) (s : ℚ) :
    Fees (u:=u) s (sa u) (sb u) (lin s) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t h
    rw [lin,phi,sq,sq,max_eq_right (by linarith),max_eq_right (by linarith),
      max_eq_right (by linarith)];ring
  · intro t h
    rw [lin,phi,sq,sq,max_eq_left (by linarith),max_eq_left (by linarith),
      max_eq_left (by linarith)];ring
  · rw [lin,phi,sa,show -u+1/2=1/2-u by ring,show sq (-u-1/2)=0 by
      rw [sq,max_eq_right (by linarith)];norm_num,
      max_eq_right (by linarith)]
    ring
  · rw [lin,phi,sb,sq,max_eq_left (by linarith),max_eq_left (by linarith),
      ← show -(1-u-1/2)=u-1/2 by ring]
    linarith only [sq_flip (1-u-1/2)]
theorem rect_fees (p : 0 ≤ u) (q : u ≤ 1) (s : ℚ) :
    Fees (u:=u) s (ca u) (cb1 u) (rect s) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t h
    rw [rect,phi,cb,cb,cb,max_eq_right (by linarith),max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · intro t h
    rw [rect,phi,cb,cb,cb,max_eq_left (by linarith),max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  · rw [rect,phi,ca,cb,cb,cb,max_eq_left (by linarith),max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [rect,phi,cb1,cb,cb,cb,max_eq_left (by linarith),max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
def height (k : ℕ) (u : ℚ) : ℚ := (k:ℚ)+1+u
def bill (s a b : ℚ) (k : ℕ) (u : ℚ) (i j : ℕ) : ℚ :=
  phi s ((j:ℚ)-i-height k u) +
  (if j=i+(k+1) then a else 0) + (if j=i+(k+2) then b else 0)
def shift (k : ℕ) (u : ℚ) (i j : ℕ) : ℚ := (j:ℚ)-i+(-(k:ℚ)-u)
theorem fees_at {a b : ℚ} {F : ℚ → ℚ} (r : Fees (u:=u) s a b F)
    (p : 0 ≤ u) (q : u ≤ 1) (i j k : ℕ) :
    bill s a b k u i (j+1) = F (shift k u i j) := by
  rw [bill,height,Nat.cast_succ,show (j:ℚ)+1-i-(k+1+u)=shift k u i j by rw [shift];ring]
  by_cases e : j=i+k
  · rw [if_pos (by omega),if_neg (by omega),add_zero,
      show shift k u i j = -u by rw [shift,e,Nat.cast_add];ring]
    exact r.2.2.1.symm
  by_cases f : j=i+k+1
  · rw [if_pos (show j+1 = i+(k+2) by omega),if_neg (by omega),add_zero,
      show shift k u i j = 1-u by rw [shift,f,Nat.cast_succ,Nat.cast_add];ring]
    exact r.2.2.2.symm
  rw [if_neg (by omega),if_neg (by omega),add_zero,add_zero]
  rcases le_total j (i+k) with l|l
  · exact (r.1 _ (by rw [shift];linarith [(show (j:ℚ)+1 ≤ i+k by exact_mod_cast
      (show j+1 ≤ i+k by omega))])).symm
  · exact (r.2.1 _ (by rw [shift];linarith [(show (i:ℚ)+k+2 ≤ j by exact_mod_cast
      (show i+k+2 ≤ j by omega))])).symm
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
theorem left_price (p : 0 ≤ u) (l : j ≤ i) :
    bill s a b k u i j = s*((i:ℚ)-j+height k u) := by
  rw [bill,if_neg (by omega),if_neg (by omega),phi,height,
    max_eq_right (by linarith [(show (j:ℚ) ≤ i by exact_mod_cast l),
      (Nat.cast_nonneg (α:=ℚ) k)])]
  ring
theorem paid (p : 0 ≤ u) (h : 1 ≤ k) (l : j ≤ i) :
    bill s a b k u i (j+1) = s*((i:ℚ)-j+(k+u)) := by
  rw [bill,if_neg (by omega),if_neg (by omega),phi,height,Nat.cast_succ,
    max_eq_right (by linarith [(show (j:ℚ) ≤ i by exact_mod_cast l),
      (Nat.cast_nonneg (α:=ℚ) k)])]
  ring
theorem penalty_two (p : 0 ≤ u) (q : u ≤ 1) (h : 1 ≤ k) (i j : ℕ) :
    weave (bill s (ca u) (cb1 u) k u) i j =
      rect s (shift k u i j) + 2*s*(if j ≤ i then 1 else 0)+
        s*(k+u)*(if j=i then 1 else 0) := by
  rw [weave,← fees_at (rect_fees p q s) p q]
  rcases lt_trichotomy j i with l|l|l
  · rw [if_pos l.le,if_neg (not_le.mpr l),if_pos l.le,if_neg l.ne,
      left_price p (by omega),paid p h l.le,Nat.cast_succ,height]
    ring
  · subst j
    rw [if_pos (le_refl _),if_pos (le_refl _),if_pos (le_refl _),
      if_pos rfl,left_price p (by omega),Nat.cast_succ,height]
    ring
  · simp [l.le,not_le.mpr l,l.ne']
theorem tile_fee (p : 0 ≤ u) (q : u ≤ 1) (h : 1 ≤ k) (r : Tangent s c)
    {l m n o : ℕ} (f : l ≤ m) (g : n ≤ o) :
    let I := Icc l m
    let J := Icc n o
    c*squareMass I J + 2*s*beforeMass I J+s*(k+u)*overlapSize I J ≤
      tile I J (bill s (ca u) (cb1 u) k u) := by
  dsimp only [tile]
  have z : (∑ i ∈ Icc l m, ∑ j ∈ Icc n o, if j=i then (1:ℚ) else 0) =
      overlapSize (Icc l m) (Icc n o) := by
    simp only [sum_ite_eq']
    exact over_cards _ _
  simp only [penalty_two p q h,sum_add_distrib,← mul_sum,z]
  exact add_le_add_left (add_le_add_left (box r f g (-(k:ℚ)-u)) _) _
def income (d : Word) (x y : ℕ) (s a b : ℚ) (k : ℕ) (u : ℚ) :=
  ∑ w ∈ full d, bill s a b k u (w.idxOf x) (w.idxOf y)
theorem income_two (w : Valid d x y) (p : 0 ≤ u) (q : u ≤ 1) (h : 1 ≤ k)
    (r : Tangent s c) :
    c*totalK d x y+2*s*P d x y+s*(k+u)*A d x y ≤ income d x y s (ca u) (cb1 u) k u := by
  rw [income,tiles w,before_count w,overlap w,totalK,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum (fun e m => tile_fee p q h r (nonzero_window w.t m x) (nonzero_window w.t m y))
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
def net (s : ℚ) (k : ℕ) (u : ℚ) (i j : ℕ) :=
  bill s (sa u) (sb u) k u i j - (if j < i then s else 0)
theorem bill_shift (i j : ℕ) :
    bill s a b k u (i+1) (j+1) = bill s a b k u i j := by
  simp only [bill,Nat.cast_succ,add_sub_add_right_eq_sub,
    show (j+1=i+1+(k+1)) ↔ j=i+(k+1) by omega,show (j+1=i+1+(k+2)) ↔ j=i+(k+2) by omega]
theorem net_x (p : 0 ≤ u) (q : u ≤ 1) (h : 1 ≤ k) (s : ℚ) (i j : ℕ) :
    net s k u i (jump i j) = lin s ((j:ℚ)+(-(k:ℚ)-u)-i) := by
  rw [net,jump,show (j:ℚ)+(-(k:ℚ)-u)-i=shift k u i j by rw [shift];ring,
    ← fees_at (lin_fees p q s) p q]
  by_cases z : j < i
  · rw [if_pos z,if_pos z,left_price p z.le,paid p h z.le,height]
    ring
  · rw [if_neg z,if_neg (by omega),sub_zero]
theorem net_y (p : 0 ≤ u) (q : u ≤ 1) (h : 1 ≤ k) (s : ℚ) (i j : ℕ) :
    net s k u (jump j i) j = lin s ((j:ℚ)+(-(i:ℚ)-1-k-u)) := by
  rw [net,jump,show (j:ℚ)+(-(i:ℚ)-1-k-u)=shift k u (i+1) j by
      rw [shift,Nat.cast_succ];ring,← fees_at (lin_fees p q s) p q]
  by_cases z : i<j
  · rw [if_pos z,if_neg (by omega),sub_zero,bill_shift]
  · rw [if_neg z,if_pos (by omega),left_price p (by omega),paid p h (by omega),
      height]
    ring
theorem net_sum (r : Valid d x y) (s u : ℚ) (k : ℕ) :
    (∑ w ∈ full d, net s k u (w.idxOf x) (w.idxOf y)) =
      income d x y s (sa u) (sb u) k u - s*P d x y := by
  have v : (full d).filter (fun w => w.idxOf y < w.idxOf x) = forward d y x := by
    ext w;rw [mem_forward r.swap,mem_filter]
  rw [income]
  simp only [net,sum_sub_distrib,← sum_filter,v,sum_const,nsmul_eq_mul]
  rw [mul_comm s]
theorem one_term (t : Topological d) {i : ℕ} (a : i < d.length) (F : Word → ℚ)
    (b : ∀ e ∈ base d i, (1-s)*s*width d i e^2/2 ≤
        ∑ j ∈ interval d i e, F (e.insertIdx j i)) :
    (1-s)*s*((Rank.W d i:ℚ)-N d/2) ≤ ∑ e ∈ full d, F e := by
  have z := wait_full t a
  have h : (1-s)*s*((Rank.W d i:ℚ)-N d/2) =
      ∑ e ∈ base d i, (1-s)*s*width d i e^2/2 := by
    rw [← sum_div,← mul_sum,sizes t a]
    have v : 2*(Rank.W d i:ℚ) = (∑ e ∈ base d i, width d i e^2) +
        ∑ e ∈ base d i, width d i e := by
      rw [z,← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    linarith only [congrArg (fun z : ℚ => (1-s)*s*z) v]
  rw [h,sum_slots t a]
  exact sum_le_sum b
theorem income_one (r : Valid d x y) (p : 0 ≤ u) (q : u ≤ 1) (h : 1 ≤ k)
    (l : 0 ≤ s) (b : s ≤ 1/2) (z : i=x ∨ i=y) :
    (1-s)*s*((Rank.W d i:ℚ)-N d/2)+s*P d x y ≤ income d x y s (sa u) (sb u) k u := by
  rw [← le_sub_iff_add_le,← net_sum r]
  rcases z with g|g
  · subst i
    apply one_term r.t r.px
    intro e m
    have a := (reduced r.t r.px).mp m
    apply le_trans (lin_sub l b (nonzero_window r.t m x) ((e.idxOf y:ℚ)+(-(k:ℚ)-u)))
    apply le_of_eq
    apply sum_congr rfl
    intro j v
    have w := (legal_window.mp v).len
    rw [(inserted a.fresh w).2,idx_after r.ne.symm w,net_x p q h]
  · subst i
    apply one_term r.t r.py
    intro e m
    have a := (reduced r.t r.py).mp m
    apply le_trans (lin_add l b (nonzero_window r.t m y) (-(e.idxOf x:ℚ)-1-k-u))
    apply le_of_eq
    apply sum_congr rfl
    intro j v
    have w := (legal_window.mp v).len
    rw [(inserted a.fresh w).2,idx_after r.ne w,net_y p q h]
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
theorem hinge (p : 0 ≤ u) (q : u ≤ 1) (i j k : ℕ) :
    max ((j:ℚ)-i-height k u) 0 =
      ((j-(i+(k+1)):ℕ):ℚ)-u*(if i+(k+1)<j then 1 else 0) := by
  rw [height]
  rcases le_or_gt j (i+(k+1)) with g|g
  · have l : (j:ℚ) ≤ i+(k+1) := by exact_mod_cast g
    rw [max_eq_right (by linarith),if_neg (not_lt.mpr g),Nat.sub_eq_zero_of_le g]
    norm_num
  · have l : (i:ℚ)+(k+1)+1 ≤ j := by exact_mod_cast g
    rw [max_eq_left (by linarith),if_pos g,Nat.cast_sub g.le]
    push_cast
    ring
theorem excess (w : Valid d x y) (p : 0 ≤ u) (q : u ≤ 1) (s : ℚ) (k : ℕ) :
    (∑ e ∈ full d, phi s (D x y e-height k u)) =
      rem d x y (k+1) - u*tail d x y (k+1)-s*((gain d x y-height k u)*N d) := by
  simp only [phi,sum_sub_distrib,← mul_sum,total_D w.t,sum_const,nsmul_eq_mul,size_eq w.t]
  rw [sub_mul,norm_gain w.t,show (Estimate.size d)=N d from rfl,mul_comm (height _ _)]
  congr 1
  rw [rem,tail,← sum_boole,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => hinge p q _ _ k)
theorem fee_sum (t : Topological d) (x y k : ℕ) (a : ℚ) :
    (∑ w ∈ full d, if w.idxOf y=w.idxOf x+(k+1) then a else 0) = a*rho d x y k := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,rho_eq t,mul_comm]
theorem accrued (w : Valid d x y) (p : 0 ≤ u) (q : u ≤ 1) (s a b : ℚ) (k : ℕ) :
    income d x y s a b k u =
      rem d x y (k+1) - u*tail d x y k -s*((gain d x y-height k u)*N d) +
        (u+a)*rho d x y k+b*rho d x y (k+1) := by
  unfold income bill
  rw [sum_add_distrib,sum_add_distrib,fee_sum w.t x y k a,fee_sum w.t x y (k+1) b]
  rw [tail_step w.t x y k]
  have z := excess w p q s k
  unfold D at z
  rw [z]
  ring
def adjust (d : Word) (x y k : ℕ) :=
  ∑ i ∈ range (k+1), (rho d x y i - A d x y)
theorem charge (w : Valid d x y) (k : ℕ) :
    adjust d x y k = N d-P d x y-tail d x y k+rho d x y k-((k:ℚ)+1)*A d x y := by
  have g : (∑ i ∈ range (k+1), rho d x y i) = tail d x y 0-tail d x y (k+1) := by
    have r := sum_range_sub (fun i => -tail d x y i) (k+1)
    simp only [neg_sub_neg] at r
    rw [← r]
    apply sum_congr rfl
    intro i _
    linarith only [tail_step w.t x y i]
  rw [adjust,sum_sub_distrib,g,tail_zero w,sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
  linarith only [tail_step w.t x y k,partition w]
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
def gross (a b c u v : ℚ) (k : ℕ) :=
  (1+u*v)*(1+v)^(k+1)+v^2*(1+v)^k*(a+b*(1+v))-c*v*((1+v)^(k+1)-1-((k:ℚ)+1)*v)
theorem upper (m : Model d x y v) (p : 0 ≤ u) (q : u ≤ 1) (k : ℕ)
    (s : ℚ) (l : c ≤ 1) (r : c ≤ u+a) (t : 0 ≤ b) :
    v*(income d x y s a b k u-c*adjust d x y k) ≤
      (1-s)*v*(gain d x y-height k u)*N d+gross a b c u v k*P d x y := by
  have g := m.trunc k
  rw [rem_step] at g
  have f := m.geom k
  have z := m.geom (k+1)
  rw [m.rate] at f z
  rw [accrued m.valid p q,charge m.valid,height,gross,m.rate,pow_succ]
  rw [pow_succ] at z
  linarith only [g,mul_le_mul_of_nonneg_left (m.tails k)
    (mul_nonneg m.pos.le (show 0 ≤ 1+u-c by linarith)),
    mul_le_mul_of_nonneg_left f (mul_nonneg m.pos.le (sub_nonneg.mpr r)),
    mul_le_mul_of_nonneg_left z (mul_nonneg m.pos.le t)]
theorem cost_nonneg (p : 0 ≤ u) (f : 0 ≤ v) (g : v ≤ 1)
    (b0 : 0 ≤ b) (a0 : 0 ≤ a) (l : c ≤ 1/6) (k : ℕ) :
    1+5/6*((k:ℚ)+1)*v ≤ gross a b c u v k := by
  have w := pow_min f (k+1)
  rw [Nat.cast_succ] at w
  have t := mul_le_mul_of_nonneg_right (show c*v ≤ 1/6 by
    linarith only [mul_le_mul_of_nonneg_right l f,g])
    (show 0 ≤ (1+v)^(k+1)-1-((k:ℚ)+1)*v by linarith)
  unfold gross
  linarith only [t,w,show 0 ≤ (((k:ℚ)+1)*v) by positivity,
    show 0 ≤ u*v*(1+v)^(k+1) by positivity,
    show 0 ≤ v^2*(1+v)^k*(a+b*(1+v)) by positivity]
def one (s u v : ℚ) (k : ℕ) :=
  gross (sa u) (sb u) 0 u v k-s*v
def both (s c u v : ℚ) (k : ℕ) :=
  gross (ca u) (cb1 u) c u v k-s*v*(2+((k:ℚ)+u)*v)+c*v*(2-v)
theorem one_nonneg (p : 0 ≤ u) (f : 0 ≤ v) (g : v ≤ 1)
    (r : s ≤ 1/2) (k : ℕ) : 0 ≤ one s u v k := by
  have z := cost_nonneg (a:=sa u) (b:=sb u) (c:=0) p f g (by unfold sb sq;positivity)
    (by unfold sa sq;positivity) (by norm_num) k
  unfold one
  linarith only [z,mul_le_mul_of_nonneg_right r f,show 0 ≤ (k:ℚ)*v by positivity,f]
theorem both_nonneg (p : 0 ≤ u) (q : u ≤ 1) (f : 0 ≤ v) (g : v ≤ 1)
    (r : Tangent s c) (k : ℕ) : 0 ≤ both s c u v k := by
  have z := cost_nonneg (a:=ca u) (b:=cb1 u) p f g (by unfold cb1;positivity)
    (by unfold ca;have := sub_nonneg.mpr q;positivity) r.cap k
  have h := mul_le_mul_of_nonneg_right r.half
    (show 0 ≤ v*(2+((k:ℚ)+u)*v) by positivity)
  have m : ((k:ℚ)+u)*v^2 ≤ ((k:ℚ)+1)*v := by
    linarith only [mul_le_mul_of_nonneg_right q f,mul_nonneg
      (show 0 ≤ ((k:ℚ)+u)*v by positivity) (sub_nonneg.mpr g)]
  unfold both
  linarith only [z,h,m,g,show 0 ≤ ((k:ℚ)+1)*v by positivity,
    mul_nonneg (mul_nonneg r.floor f) (show 0 ≤ 2-v by linarith)]
theorem norm_wait (t : Topological d) (i : ℕ) :
    Estimate.wait d i * N d = (Rank.W d i:ℚ) := by
  rw [Estimate.wait_ratio,N,div_mul_cancel₀ _ (Estimate.spos t).ne']
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
def paidOne (s u v : ℚ) (k : ℕ) :=
  (1-s)*v*(height k u-s/2)-one s u v k*Estimate.q₀
def paidBoth (s c u v : ℚ) (k : ℕ) :=
  v*((1-s)*height k u-2*c)-both s c u v k*Estimate.q₀
theorem single (m : Model d x y v) (p : 0 ≤ u) (q : u ≤ 1) (h : 1 ≤ k)
    (l : 0 ≤ s) (b : s ≤ 1/2) (z : i=x ∨ i=y) :
    paidOne s u v k + (1-s)*s*v*Estimate.wait d i ≤ (1-s)*v*gain d x y := by
  have f := upper (a:=sa u) (b:=sb u) (c:=0) m p q k s (by norm_num)
    (by unfold sa sq;positivity) (by unfold sb sq;positivity)
  have g := mul_le_mul_of_nonneg_right ((div_le_iff₀ (show 0<N d from Estimate.spos m.valid.t)).mp m.small) (one_nonneg p m.pos.le m.top b k)
  apply le_of_mul_le_mul_right _ (show 0<N d from Estimate.spos m.valid.t)
  rw [paidOne,add_mul,mul_assoc _ (Estimate.wait d i),norm_wait m.valid.t]
  unfold one at g ⊢
  linarith only [f,g,mul_le_mul_of_nonneg_left (income_one m.valid p q h l b z) m.pos.le]
theorem dual (m : Model d x y v) (p : 0 ≤ u) (q : u ≤ 1) (h : 1 ≤ k)
    (r : Tangent s c) :
    paidBoth s c u v k + c*v*(Estimate.wait d x+Estimate.wait d y) ≤ (1-s)*v*gain d x y := by
  have a : c ≤ u+ca u := by
    unfold ca
    linarith only [p,r.cap,mul_nonneg (sq_nonneg u) (sub_nonneg.mpr q),sq_nonneg u]
  have f := upper (a:=ca u) (b:=cb1 u) m p q k s (by linarith only [r.cap]) a
    (by unfold cb1;positivity)
  have g := mul_le_mul_of_nonneg_right ((div_le_iff₀ (show 0<N d from Estimate.spos m.valid.t)).mp m.small) (both_nonneg p q m.pos.le m.top r k)
  have b := signs m.valid (range (k+1))
  have z := income_two m.valid p q h r
  have w := mul_le_mul_of_nonneg_left b (mul_nonneg m.pos.le r.floor)
  apply le_of_mul_le_mul_right _ (show 0<N d from Estimate.spos m.valid.t)
  rw [paidBoth,add_mul,mul_assoc _ (Estimate.wait d x+_),add_mul (Estimate.wait d x),
    norm_wait m.valid.t,norm_wait m.valid.t]
  unfold both at g ⊢
  unfold adjust at f
  rw [m.rate] at z w f
  linarith only [f,g,w,mul_le_mul_of_nonneg_left z m.pos.le]
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
theorem power_order2 (p : 0 ≤ v) (k : ℕ) :
    1+((k:ℚ)+1)*v+((k:ℚ)+1)*k*v^2/2 ≤ (1+v)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1),Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+v by positivity),
      show 0 ≤ ((k:ℚ)+1)*k*v^3 by positivity]
theorem quadratic_fee (p : 0 ≤ u) (q : u ≤ 1) : sa u ≤ ca u := by
  unfold sa sq ca
  rcases le_total u (1/2) with g|g
  · rw [max_eq_left (sub_nonneg.mpr g)]
    linarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr g),
      mul_nonneg (show 0 ≤ 1/2-u by linarith) (show 0 ≤ 1/2+u by linarith)]
  · rw [max_eq_right (sub_nonpos.mpr g)]
    linarith only [pow_nonneg (sub_nonneg.mpr q) 3]
theorem cap_fee (p : 0 ≤ u) (q : u ≤ 1) :
    ca u+cb1 u ≤ 1/6 ∧ sa u+sb u ≤ 1/6 := by
  have g : ca u+cb1 u ≤ 1/6 := by
    unfold ca cb1
    linarith only [mul_nonneg p (sub_nonneg.mpr q)]
  have l : sb u ≤ cb1 u := by
    have z := quadratic_fee (sub_nonneg.mpr q) (by linarith)
    rw [sa,ca,show 1/2-(1-u)=u-1/2 by ring,sub_sub_cancel] at z
    exact z
  exact ⟨g,(add_le_add (quadratic_fee p q) l).trans g⟩
theorem long_correction (l : 0 < v) (r : v ≤ 1/40) (p : 0 ≤ u) (q : u ≤ 1)
    (e : (k:ℚ)+u=1/v) (aa : 0 ≤ a) (ab : a+b ≤ 1/6) (ac : 0 ≤ c) :
    gross a b c u v k ≤ (300000000/100000003)*(4531/5000)*(1+511/1000*v)-c*v*(39/80) := by
  have z := Envelope.power_long (k:=k+1) l r p q
    (by rw [Nat.cast_succ];linarith only [e])
  have d : 39/80 ≤ (1+v)^(k+1)-1-((k:ℚ)+1)*v := by
    have h : ((k:ℚ)+u)*v = 1 := by rw [e,one_div_mul_cancel l.ne']
    have x : 39/40 ≤ (k:ℚ)*v := by linarith only [h,mul_le_mul_of_nonneg_right q l.le,r]
    have y : 1 ≤ ((k:ℚ)+1)*v := by linarith only [h,mul_le_mul_of_nonneg_right q l.le]
    linarith only [power_order2 l.le k,mul_le_mul y x (by norm_num) (by positivity)]
  have t : v^2*(1+v)^k*(a+b*(1+v)) ≤
      Envelope.lift v (k+1) u*(v^2/6) := by
    unfold Envelope.lift
    rw [pow_succ _ k]
    have g : a+b*(1+v) ≤ (1+v)*(1+u*v)/6 := by
      linarith only [mul_le_mul_of_nonneg_right ab (show 0 ≤ 1+v by positivity),
        mul_nonneg aa l.le,show 0 ≤ (1+v)*u*v by positivity]
    linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ v^2*(1+v)^k by positivity)]
  unfold Envelope.lift at t z
  unfold gross
  linarith only [z,t,mul_le_mul_of_nonneg_left d (mul_nonneg ac l.le)]
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
def η : ℚ := 147/2000
def σ : ℚ := 469/5000
def t0 : ℚ := η*(1-σ)
theorem base_tangent : Tangent σ t0 := by
  constructor <;> norm_num [σ,t0,η]
theorem long_index (l : 0 < v) (r : v ≤ 1/40) :
    ∃ k : ℕ, ∃ u : ℚ, 0 ≤ u ∧ u ≤ 1 ∧ 1 ≤ k ∧ (k:ℚ)+u=1/v := by
  obtain ⟨k,u,p,q,e⟩ := split_real (one_div_pos.mpr l).le
  have g : 40 ≤ 1/v := (le_div_iff₀ l).mpr (by linarith)
  refine ⟨k,u,p,q.le,?_,e⟩
  exact_mod_cast (show (1:ℚ) ≤ k by linarith)
theorem far_one (m : Model d x y v) (r : v ≤ 1/40) (z : i=x ∨ i=y) :
    472/1000+σ*Estimate.wait d i ≤ gain d x y := by
  obtain ⟨k,u,p,q,h,e⟩ := long_index m.pos r
  have g := long_correction (c:=0) m.pos r p q e
    (by unfold sa sq;positivity) (cap_fee p q).2 le_rfl
  have a := single m p q h base_tangent.pos.le base_tangent.half z
  apply le_of_mul_le_mul_left _ (mul_pos (show 0<1-σ by norm_num [σ]) m.pos)
  have f : ((k:ℚ)+u)*v = 1 := by rw [e,one_div_mul_cancel m.pos.ne']
  unfold paidOne one height Estimate.q₀ at a
  unfold σ at a ⊢
  linarith only [f,g,a,m.pos]
theorem far_both (m : Model d x y v) (r : v ≤ 1/40) :
    407/1000+η*(Estimate.wait d x+Estimate.wait d y) ≤ gain d x y := by
  obtain ⟨k,u,p,q,h,e⟩ := long_index m.pos r
  have g := long_correction m.pos r p q e
    (by unfold ca; have := sub_nonneg.mpr q; positivity) (cap_fee p q).1 base_tangent.floor
  have a := dual m p q h base_tangent
  apply le_of_mul_le_mul_left _ (mul_pos (show 0<1-σ by norm_num [σ]) m.pos)
  have f : ((k:ℚ)+u)*v = 1 := by rw [e,one_div_mul_cancel m.pos.ne']
  unfold paidBoth both height Estimate.q₀ at a
  rw [f] at a
  unfold t0 σ η at a g
  unfold σ η
  linarith only [f,g,a,m.pos,sq_nonneg v]
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
variable {f g : ℚ → ℚ} {m n l r : ℚ}
def Cup (f : ℚ → ℚ) : Prop :=
  ∀ ⦃l v r : ℚ⦄, 0 ≤ l → l ≤ v → v ≤ r →
    (r-l)*f v ≤ (r-v)*f l+(v-l)*f r
theorem Cup.add (h : Cup f) (j : Cup g) : Cup (fun x => f x + g x) := by
  intro l v r a b c
  linarith only [h a b c,j a b c]
theorem Cup.scale (h : Cup f) (b : 0 ≤ m) : Cup (fun x => m*f x) := by
  intro l v r u p q
  linarith only [mul_le_mul_of_nonneg_left (h u p q) b]
theorem Cup.affine (h : Cup f) (a b : ℚ) : Cup (fun x => f x + a*x+b) := by
  intro l v r u p q
  linarith only [h u p q]
theorem Cup.congr (h : Cup f) (a : ∀ x, f x = g x) : Cup g := funext a ▸ h
theorem Cup.times (h : Cup f) (b : ∀ {l r : ℚ}, 0 ≤ l → l ≤ r → f l ≤ f r) :
    Cup (fun x => x*f x) := by
  intro l v r u p q
  have z := mul_nonneg (mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q))
    (sub_nonneg.mpr (b u (p.trans q)))
  linarith only [mul_le_mul_of_nonneg_left (h u p q) (u.trans p),z]
theorem Cup.inside (h : Cup f) (u : 0 ≤ l) (p : l ≤ v) (q : v ≤ r)
    (a : f l ≤ m*l+n) (b : f r ≤ m*r+n) : f v ≤ m*v+n := by
  rcases (p.trans q).eq_or_lt with g|g
  · have t : v=l := by linarith
    rwa [t]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr g)
  linarith only [h u p q,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr q),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr p)]
def rise (k : ℕ) (v : ℚ) := (1+v)^k - 1-(k:ℚ)*v
theorem rise_step (k : ℕ) (v : ℚ) :
    rise (k+1) v = (1+v)*rise k v+k*v^2 := by
  unfold rise; rw [pow_succ,Nat.cast_succ];ring
theorem rise_nonneg (p : 0 ≤ v) (k : ℕ) : 0 ≤ rise k v := by
  unfold rise;linarith only [pow_min p k]
theorem rise_mono (k : ℕ) (p : 0 ≤ l) (q : l ≤ r) : rise k l ≤ rise k r := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise_step,rise_step]
    exact add_le_add (mul_le_mul (by linarith) ih (rise_nonneg p _) (by linarith))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p q 2) (by positivity))
theorem cup_pow (k : ℕ) : Cup (fun v => (1+v)^k) := by
  intro l v r u p q
  have z := convex_power (show 0 ≤ 1+l by linarith) (add_le_add_right p 1)
    (add_le_add_right q 1) k
  linarith only [z]
theorem cup_sq_pow (k : ℕ) : Cup (fun v => v^2*(1+v)^k) := by
  have h := (cup_pow k).times fun {l r} p q => pow_le_pow_left₀ (by linarith)
    (by linarith) _
  refine (h.times (fun {l r} p q => mul_le_mul q
    (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity) (p.trans q))).congr ?_
  intro v; ring
theorem cup_rise (k : ℕ) : Cup (fun v => v*rise k v) := by
  have a : Cup (rise k) := ((cup_pow k).affine (-(k:ℚ)) (-1)).congr (by intro x;rw [rise];ring)
  exact a.times (rise_mono k)
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
theorem cup_one (p : 0 ≤ u) (s : ℚ) (k : ℕ) :
    Cup (fun v => -paidOne s u v k) := by
  have a : Cup (fun v => v*(1+v)^(k+1)) :=
    (cup_pow (k+1)).times fun {l r} b h => pow_le_pow_left₀ (by linarith) (by linarith) _
  have g : 0 ≤ sa u := by unfold sa sq;positivity
  have l : 0 ≤ sb u := by unfold sb sq;positivity
  refine ((((((cup_pow (k+1)).add (a.scale p)).add ((cup_sq_pow k).scale g)).add
    ((cup_sq_pow (k+1)).scale l)).scale (show (0:ℚ)≤Estimate.q₀ by norm_num [Estimate.q₀])).affine
    (-(1-s)*(height k u-s/2)-s*Estimate.q₀) 0).congr ?_
  intro v
  unfold paidOne one gross
  rw [pow_succ _ k]
  ring
theorem cup_both (p : 0 ≤ u) (q : u ≤ 1) (r : Tangent s c) (h : 1 ≤ k) :
    Cup (fun v => -paidBoth s c u v k) := by
  have f : 0 ≤ 1+u-c := by linarith only [r.cap,p]
  have z : 0 ≤ u+ca u-c := by
    unfold ca
    linarith only [r.cap,p,mul_nonneg (sq_nonneg u) (sub_nonneg.mpr q),sq_nonneg u]
  have b : 0 ≤ cb1 u := by unfold cb1;positivity
  have w : 0 ≤ (1+u-c)*k+c*k-s*(k+u) := by
    have e : (1:ℚ) ≤ k := by exact_mod_cast h
    linarith only [p,e,mul_le_mul_of_nonneg_right e p,
      mul_le_mul_of_nonneg_right r.half (show 0 ≤ (k:ℚ)+u by positivity)]
  have l : Cup (fun v => v^2) := by intro l v r t p q;exact convex_power t p q 2
  refine (((((((cup_pow k).add ((cup_rise k).scale f)).add ((cup_sq_pow k).scale z)).add
    ((cup_sq_pow (k+1)).scale b)).add (l.scale w)).scale
    (show (0:ℚ)≤Estimate.q₀ by norm_num [Estimate.q₀])).affine ((1+u+2*c-2*s)*Estimate.q₀-((1-s)*height k u-2*c)) 0).congr ?_
  intro v
  unfold paidBoth both gross rise
  rw [pow_succ _ k]
  ring
def floorLine (n : ℕ) (v : ℚ) : ℚ :=
  if n=0 then 5*v/2-(1+5*v/2+2*v^2)*Estimate.q₀
  else if n=1 then 49*v/100+493/5000 else floorK n v
theorem floor_valid (m : Model d x y v) (n : ℕ) :
    floorLine n v ≤ v*gain d x y := by
  unfold floorLine
  have l := m.pos
  split
  · linarith only [m.L_zero,mul_le_mul_of_nonneg_right m.limit
      (show 0 ≤ 1+5*v/2+2*v^2 by positivity)]
  split
  · have z := mul_le_mul_of_nonneg_left m.line l.le
    rw [show v*(49/100+493/5000*(1/v))=49/100*v+493/5000 by field_simp [l.ne']] at z
    linarith only [z]
  unfold floorK
  linarith only [m.lower n,mul_le_mul_of_nonneg_right m.limit
    (show 0 ≤ (1+v)^n by positivity)]
theorem cup_floor (n : ℕ) : Cup (fun v => -floorLine n v) := by
  by_cases a : n=0
  · have g : Cup (fun v => v^2) := by intro l v r t p q;exact convex_power t p q 2
    exact ((g.scale (show (0:ℚ)≤2*Estimate.q₀ by norm_num [Estimate.q₀])).affine (-5/2*(1-Estimate.q₀)) Estimate.q₀).congr (by
      intro v;simp only [floorLine,a,ite_true];ring)
  by_cases z : n=1
  · intro l v r _ _ _
    simp only [floorLine,if_neg a,if_pos z]
    exact le_of_eq (by ring)
  refine (((cup_pow n).scale (show (0:ℚ)≤Estimate.q₀ by norm_num [Estimate.q₀])).affine (-(n:ℚ)) 0).congr ?_
  intro v
  rw [floorLine,if_neg a,if_neg z,floorK]
  ring
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
structure Ticket where
  s : ℚ
  c : ℚ
  u : ℚ
  k : ℕ
  mix : ℕ
namespace Ticket
def price (t : Ticket) (solo : Bool) (v : ℚ) : ℚ :=
  if solo then paidOne t.s t.u v t.k else paidBoth t.s t.c t.u v t.k
def rate (t : Ticket) (solo : Bool) : ℚ := if solo then (1-t.s)*t.s else t.c
def fee (solo : Bool) : ℚ := if solo then σ else η
def demand (solo : Bool) (d : Word) (x y i : ℕ) :=
  if solo then Estimate.wait d i else Estimate.wait d x+Estimate.wait d y
def balance (t : Ticket) (solo : Bool) (z B v : ℚ) : ℚ :=
  let f := fee solo
  let r := t.rate solo
  let w := 1-t.s
  let a := r-w*f
  if t.mix = 0 then -t.price solo v+(w*B-a*z)*v
  else f*(-t.price solo v)+a*(-floorLine (t.mix-1) v)+(r*B)*v
variable {solo : Bool} {t : Ticket} {B : ℚ}
def valid (t : Ticket) (solo : Bool) : Bool :=
  decide (0 < t.s ∧ t.s ≤ 1/2 ∧ 0 ≤ t.c ∧ t.c ≤ 1/6 ∧ t.c ≤ t.s ∧
    8*t.s^3 ≤ 9*(t.s-t.c)^2 ∧ 0 ≤ t.u ∧ t.u ≤ 1 ∧ 1 ≤ t.k ∧
    (1-t.s)*fee solo ≤ t.rate solo)
theorem positive (solo : Bool) : 0 < fee solo := by cases solo <;> norm_num [fee,η,σ]
theorem data (h : t.valid solo = true) :
    Tangent t.s t.c ∧ 0 ≤ t.u ∧ t.u ≤ 1 ∧ 1 ≤ t.k ∧ 0 ≤ t.rate solo - (1-t.s)*fee solo := by
  rw [valid,decide_eq_true_eq] at h
  obtain ⟨l,r,a,b,c,d,p,q,u,z⟩ := h
  exact ⟨⟨l,r,a,b,c,d⟩,p,q,u,sub_nonneg.mpr z⟩
theorem convex (h : t.valid solo = true) (z B : ℚ) : Cup (t.balance solo z B) := by
  obtain ⟨r,p,q,w,g⟩ := data h
  have f : Cup (fun v => -t.price solo v) := by
    cases solo
    · exact cup_both p q r w
    · exact cup_one p t.s t.k
  by_cases a : t.mix=0
  · exact (f.affine ((1-t.s)*B-(t.rate solo-(1-t.s)*fee solo)*z) 0).congr
      (by intro x;simp only [balance,a,ite_true,add_zero])
  exact (((f.scale (positive solo).le).add ((cup_floor (t.mix-1)).scale g)).affine
    (t.rate solo*B) 0).congr (by intro x;simp only [balance,if_neg a,add_zero])
theorem valid_price (h : t.valid solo = true) (m : Model d x y v) (e : i=x ∨ i=y) :
    t.price solo v+t.rate solo*v*demand solo d x y i ≤ (1-t.s)*v*gain d x y := by
  obtain ⟨r,p,q,w,_⟩ := data h
  cases solo
  · exact dual m p q w r
  · exact single m p q w r.pos.le r.half e
theorem spend (h : t.valid solo = true) (m : Model d x y v) (e : i=x ∨ i=y)
    (b : z ≤ demand solo d x y i) (l : t.balance solo z B v ≤ 0) :
    B+fee solo*demand solo d x y i ≤ gain d x y := by
  obtain ⟨r,_,_,_,g⟩ := data h
  have a := valid_price h m e
  have w : 0 < 1-t.s := by linarith only [r.half]
  unfold balance at l
  dsimp only at l
  split at l
  · apply le_of_mul_le_mul_left _ (mul_pos w m.pos)
    linarith only [l,a,mul_le_mul_of_nonneg_left b (mul_nonneg g m.pos.le)]
  · have u := positive solo
    have q : 0 < t.rate solo := by linarith only [mul_pos w u,g]
    apply le_of_mul_le_mul_left _ (mul_pos q m.pos)
    linarith only [l,mul_le_mul_of_nonneg_left a u.le,
      mul_le_mul_of_nonneg_left (floor_valid m (t.mix-1)) g]
end Ticket
end Loss
end
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
structure Panel where
  stop : ℕ
  mix : ℕ
  slope : ℕ
  shiftBy : ℕ
  tax : ℕ
  deriving Repr
namespace Panel
def point (p : Panel) : ℚ := 100/(p.stop:ℚ)
def read (p : Panel) : Ticket :=
  ⟨p.slope/10000,p.tax/100000000,(p.shiftBy%20:ℕ)/20,p.shiftBy/20-1,p.mix⟩
def test (p : Panel) (solo : Bool) (z B r : ℚ) : Bool :=
  p.read.valid solo && decide (p.read.balance solo z B p.point ≤ 0) &&
    decide (p.read.balance solo z B r ≤ 0)
def testAll (solo : Bool) (z B : ℚ) : ℚ → List Panel → Bool
  | r, [] => decide (r ≤ 1/40)
  | r, p::ps => p.test solo z B r && testAll solo z B p.point ps
variable {solo : Bool} {r B : ℚ} {p : Panel}
theorem point_nonneg (p : Panel) : 0 ≤ p.point := by unfold point;positivity
theorem lemma_test (m : Model d x y v) (e : i=x ∨ i=y)
    (b : z ≤ Ticket.demand solo d x y i) (h : p.test solo z B r = true)
    (l : p.point ≤ v) (q : v ≤ r) :
    B+Ticket.fee solo*Ticket.demand solo d x y i ≤ gain d x y := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  apply Ticket.spend h.1.1 m e b
  have g := Ticket.convex h.1.1 z B
  simpa only [zero_mul,add_zero] using g.inside (m:=0) (n:=0) p.point_nonneg l q
    (by simpa using h.1.2) (by simpa using h.2)
theorem all (m : Model d x y v) (e : i=x ∨ i=y)
    (b : z ≤ Ticket.demand solo d x y i) (c : (if solo then B≤472/1000 else B≤407/1000))
    (ps : List Panel) (h : testAll solo z B r ps = true) (q : v ≤ r) :
    B+Ticket.fee solo*Ticket.demand solo d x y i ≤ gain d x y := by
  induction ps generalizing r with
  | nil =>
    rw [testAll,decide_eq_true_eq] at h
    cases solo
    · exact le_trans (add_le_add_left (show B≤407/1000 from c) _) (far_both m (q.trans h))
    · exact le_trans (add_le_add_left (show B≤472/1000 from c) _) (far_one m (q.trans h) e)
  | cons p ps ih =>
    rw [testAll,Bool.and_eq_true] at h
    rcases le_total p.point v with z|z
    · exact lemma_test m e b h.1 z q
    · exact ih h.2 z
end Panel
end Loss
end
end

section
namespace Loss
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
def rows387 : List Panel := [
  ⟨164,1,2750,43,13903636⟩,
  ⟨192,4,2200,51,12271233⟩,
  ⟨221,4,1120,61,7666128⟩,
  ⟨239,5,970,65,6851728⟩,
  ⟨265,5,1250,67,8333333⟩,
  ⟨291,5,1250,74,8333333⟩,
  ⟨347,6,970,83,6851728⟩,
  ⟨406,6,938,95,6671505⟩,
  ⟨486,7,938,109,6671505⟩,
  ⟨585,8,938,127,6671505⟩,
  ⟨697,10,938,148,6671505⟩,
  ⟨824,11,938,172,6671505⟩,
  ⟨976,13,938,200,6671505⟩,
  ⟨1136,15,938,231,6671505⟩,
  ⟨1316,17,938,265,6671505⟩,
  ⟨1516,19,938,303,6671505⟩,
  ⟨1734,21,938,345,6671505⟩,
  ⟨1968,24,938,390,6671505⟩,
  ⟨2221,26,938,439,6671505⟩,
  ⟨2497,26,938,492,6671505⟩,
  ⟨2793,33,938,549,6671505⟩,
  ⟨3109,36,938,610,6671505⟩,
  ⟨3444,40,938,675,6671505⟩,
  ⟨3807,44,938,745,6671505⟩,
  ⟨4000,44,938,802,6671505⟩]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem rays387 : Panel.testAll false 0 (387/1000) 1 rows387 = true := by
  decide +kernel
end Loss
end

section
namespace Loss
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
def rows390 : List Panel := [
  ⟨238,0,3000,51,14508066⟩,
  ⟨275,0,1250,71,8333333⟩,
  ⟨327,0,938,80,6671505⟩,
  ⟨376,6,938,90,6671505⟩,
  ⟨448,7,938,102,6671505⟩,
  ⟨517,8,938,116,6671505⟩,
  ⟨606,9,938,132,6671505⟩,
  ⟨713,9,938,152,6671505⟩,
  ⟨830,11,938,174,6671505⟩,
  ⟨971,13,938,200,6671505⟩,
  ⟨1127,13,938,230,6671505⟩,
  ⟨1302,16,938,263,6671505⟩,
  ⟨1496,18,938,300,6671505⟩,
  ⟨1704,21,938,340,6671505⟩,
  ⟨1928,23,938,383,6671505⟩,
  ⟨2171,26,938,430,6671505⟩,
  ⟨2436,26,938,481,6671505⟩,
  ⟨2714,32,938,535,6671505⟩,
  ⟨3015,35,938,593,6671505⟩,
  ⟨3335,39,938,655,6671505⟩,
  ⟨3677,42,938,721,6671505⟩,
  ⟨4000,45,938,788,6671505⟩]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem rays390 : Panel.testAll false 6 (390/1000) 1 rows390 = true := by
  decide +kernel
end Loss
end

section
namespace Loss
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
def rows397 : List Panel := [
  ⟨281,0,3000,54,14508066⟩,
  ⟨339,0,1250,82,8333333⟩,
  ⟨356,0,1000,89,7018576⟩,
  ⟨369,6,938,92,6671505⟩,
  ⟨383,6,938,95,6671505⟩,
  ⟨437,7,938,102,6671505⟩,
  ⟨485,7,938,112,6671505⟩,
  ⟨556,8,938,124,6671505⟩,
  ⟨643,9,938,140,6671505⟩,
  ⟨727,10,938,157,6671505⟩,
  ⟨824,11,938,175,6671505⟩,
  ⟨935,12,938,196,6671505⟩,
  ⟨1071,13,938,221,6671505⟩,
  ⟨1215,2,938,249,6671505⟩,
  ⟨1365,17,938,278,6671505⟩,
  ⟨1534,19,938,310,6671505⟩,
  ⟨1722,20,938,346,6671505⟩,
  ⟨1924,23,938,385,6671505⟩,
  ⟨2142,25,938,427,6671505⟩,
  ⟨2374,27,938,472,6671505⟩,
  ⟨2624,31,938,520,6671505⟩,
  ⟨2886,34,938,571,6671505⟩,
  ⟨3171,37,938,626,6671505⟩,
  ⟨3475,37,938,685,6671505⟩,
  ⟨3794,44,938,747,6671505⟩,
  ⟨4000,46,938,800,6671505⟩]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem rays397 : Panel.testAll false 7 (397/1000) 1 rows397 = true := by
  decide +kernel
end Loss
end

section
namespace Loss
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
def rows403 : List Panel := [
  ⟨323,0,3500,56,15477932⟩,
  ⟨385,0,1500,91,9522774⟩,
  ⟨421,0,1000,101,7018576⟩,
  ⟨441,0,938,106,6671505⟩,
  ⟨459,7,938,110,6671505⟩,
  ⟨471,7,938,113,6671505⟩,
  ⟨526,8,938,120,6671505⟩,
  ⟨572,8,938,130,6671505⟩,
  ⟨638,9,938,141,6671505⟩,
  ⟨700,10,938,154,6671505⟩,
  ⟨778,11,938,168,6671505⟩,
  ⟨869,12,938,185,6671505⟩,
  ⟨970,13,938,204,6671505⟩,
  ⟨1084,13,938,226,6671505⟩,
  ⟨1204,15,938,249,6671505⟩,
  ⟨1333,17,938,274,6671505⟩,
  ⟨1482,18,938,302,6671505⟩,
  ⟨1635,20,938,332,6671505⟩,
  ⟨1803,22,938,364,6671505⟩,
  ⟨1991,23,938,400,6671505⟩,
  ⟨2184,26,938,438,6671505⟩,
  ⟨2391,28,938,478,6671505⟩,
  ⟨2616,31,938,521,6671505⟩,
  ⟨2852,33,938,567,6671505⟩,
  ⟨3103,35,938,616,6671505⟩,
  ⟨3372,38,938,668,6671505⟩,
  ⟨3656,42,938,723,6671505⟩,
  ⟨3960,45,938,782,6671505⟩,
  ⟨4000,46,938,820,6671505⟩]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem rays403 : Panel.testAll false 8 (403/1000) 1 rows403 = true := by
  decide +kernel
end Loss
end

section
namespace Loss
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
def rows407 : List Panel := [
  ⟨414,0,3500,62,15477932⟩,
  ⟨504,0,1500,112,9522774⟩,
  ⟨541,0,1000,125,7018576⟩,
  ⟨559,0,938,130,6671505⟩,
  ⟨571,0,938,133,6671505⟩,
  ⟨624,9,938,140,6671505⟩,
  ⟨671,9,938,150,6671505⟩,
  ⟨736,10,938,161,6671505⟩,
  ⟨793,11,938,173,6671505⟩,
  ⟨866,12,938,186,6671505⟩,
  ⟨952,12,938,202,6671505⟩,
  ⟨1052,14,938,221,6671505⟩,
  ⟨1161,14,938,242,6671505⟩,
  ⟨1275,16,938,264,6671505⟩,
  ⟨1399,17,938,288,6671505⟩,
  ⟨1527,19,938,313,6671505⟩,
  ⟨1676,20,938,341,6671505⟩,
  ⟨1829,22,938,371,6671505⟩,
  ⟨1996,24,938,403,6671505⟩,
  ⟨2169,26,938,437,6671505⟩,
  ⟨2356,28,938,473,6671505⟩,
  ⟨2557,28,938,512,6671505⟩,
  ⟨2769,32,938,553,6671505⟩,
  ⟨2995,34,938,597,6671505⟩,
  ⟨3239,37,938,644,6671505⟩,
  ⟨3494,38,938,694,6671505⟩,
  ⟨3763,43,938,746,6671505⟩,
  ⟨4000,46,938,797,6671505⟩]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem rays407 : Panel.testAll false 10 (407/1000) 1 rows407 = true := by
  decide +kernel
end Loss
end

section
namespace Loss
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
def rows453 : List Panel := [
  ⟨169,1,2500,40,13214886⟩,
  ⟨218,4,1800,55,10800000⟩,
  ⟨243,5,938,64,6671505⟩,
  ⟨303,5,1500,69,9522774⟩,
  ⟨363,6,1000,84,7018576⟩,
  ⟨435,7,938,98,6671505⟩,
  ⟨523,7,1000,114,7018576⟩,
  ⟨624,8,1000,133,7018576⟩,
  ⟨740,10,938,155,6671505⟩,
  ⟨869,11,970,179,6851728⟩,
  ⟨1014,13,938,207,6671505⟩,
  ⟨1171,15,938,237,6671505⟩,
  ⟨1343,17,938,270,6671505⟩,
  ⟨1531,19,938,306,6671505⟩,
  ⟨1733,21,938,345,6671505⟩,
  ⟨1951,23,938,387,6671505⟩,
  ⟨2183,26,938,432,6671505⟩,
  ⟨2431,29,938,480,6671505⟩,
  ⟨2694,32,938,531,6671505⟩,
  ⟨2977,35,938,586,6671505⟩,
  ⟨3276,38,938,644,6671505⟩,
  ⟨3589,41,938,705,6671505⟩,
  ⟨3923,45,938,770,6671505⟩,
  ⟨4000,46,938,812,6671505⟩]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem rays453 : Panel.testAll true 0 (453/1000) 1 rows453 = true := by
  decide +kernel
end Loss
end

section
namespace Loss
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
def rows463 : List Panel := [
  ⟨266,0,3000,49,14508066⟩,
  ⟨302,0,1250,75,8333333⟩,
  ⟨322,6,938,81,6671505⟩,
  ⟨351,6,1000,85,7018576⟩,
  ⟨396,6,1000,93,7018576⟩,
  ⟨446,7,938,103,6671505⟩,
  ⟨507,7,970,114,6851728⟩,
  ⟨576,8,938,127,6671505⟩,
  ⟨656,9,938,142,6671505⟩,
  ⟨746,10,938,159,6671505⟩,
  ⟨846,11,938,178,6671505⟩,
  ⟨956,13,938,199,6671505⟩,
  ⟨1076,14,938,222,6671505⟩,
  ⟨1206,15,938,247,6671505⟩,
  ⟨1347,17,938,274,6671505⟩,
  ⟨1502,19,938,304,6671505⟩,
  ⟨1667,20,938,336,6671505⟩,
  ⟨1843,22,938,370,6671505⟩,
  ⟨2029,24,938,406,6671505⟩,
  ⟨2229,27,938,445,6671505⟩,
  ⟨2440,29,938,486,6671505⟩,
  ⟨2661,31,938,529,6671505⟩,
  ⟨2898,34,938,575,6671505⟩,
  ⟨3144,37,938,623,6671505⟩,
  ⟨3405,39,938,674,6671505⟩,
  ⟨3677,42,938,727,6671505⟩,
  ⟨3963,46,938,783,6671505⟩,
  ⟨4000,46,938,816,6671505⟩]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem rays463 : Panel.testAll true 4 (463/1000) 1 rows463 = true := by
  decide +kernel
end Loss
end

section
namespace Loss
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
def rows468 : List Panel := [
  ⟨336,0,3500,53,15477932⟩,
  ⟨386,0,1500,90,9522774⟩,
  ⟨407,0,970,98,6851728⟩,
  ⟨434,7,938,103,6671505⟩,
  ⟨470,7,970,109,6851728⟩,
  ⟨513,8,938,117,6671505⟩,
  ⟨562,8,970,126,6851728⟩,
  ⟨620,9,938,137,6671505⟩,
  ⟨684,9,970,149,6851728⟩,
  ⟨757,10,938,163,6671505⟩,
  ⟨842,11,938,179,6671505⟩,
  ⟨931,12,938,196,6671505⟩,
  ⟨1030,13,938,215,6671505⟩,
  ⟨1139,15,938,236,6671505⟩,
  ⟨1253,16,938,258,6671505⟩,
  ⟨1377,17,938,282,6671505⟩,
  ⟨1512,19,938,308,6671505⟩,
  ⟨1656,20,938,336,6671505⟩,
  ⟨1811,22,938,366,6671505⟩,
  ⟨1976,24,938,398,6671505⟩,
  ⟨2145,26,938,431,6671505⟩,
  ⟨2325,28,938,466,6671505⟩,
  ⟨2515,30,938,503,6671505⟩,
  ⟨2715,32,938,542,6671505⟩,
  ⟨2925,34,938,583,6671505⟩,
  ⟨3145,37,938,626,6671505⟩,
  ⟨3376,39,938,671,6671505⟩,
  ⟨3621,42,938,719,6671505⟩,
  ⟨3877,45,938,769,6671505⟩,
  ⟨4000,46,938,807,6671505⟩]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem rays468 : Panel.testAll true 5 (468/1000) 1 rows468 = true := by
  decide +kernel
end Loss
end

section
namespace Loss
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
def rows472 : List Panel := [
  ⟨403,0,3500,56,15477932⟩,
  ⟨471,0,1500,106,9522774⟩,
  ⟨490,0,1000,115,7018576⟩,
  ⟨510,8,938,119,6671505⟩,
  ⟨532,8,938,123,6671505⟩,
  ⟨561,8,970,128,6851728⟩,
  ⟨599,9,938,135,6671505⟩,
  ⟨641,9,938,143,6671505⟩,
  ⟨690,10,938,152,6671505⟩,
  ⟨748,10,938,163,6671505⟩,
  ⟨811,11,938,175,6671505⟩,
  ⟨879,12,938,188,6671505⟩,
  ⟨952,12,938,202,6671505⟩,
  ⟨1036,13,938,218,6671505⟩,
  ⟨1124,14,938,235,6671505⟩,
  ⟨1223,15,938,254,6671505⟩,
  ⟨1326,17,938,274,6671505⟩,
  ⟨1440,18,938,296,6671505⟩,
  ⟨1559,19,938,319,6671505⟩,
  ⟨1687,21,938,344,6671505⟩,
  ⟨1821,22,938,370,6671505⟩,
  ⟨1965,24,938,398,6671505⟩,
  ⟨2114,25,938,427,6671505⟩,
  ⟨2273,27,938,458,6671505⟩,
  ⟨2437,29,938,490,6671505⟩,
  ⟨2611,31,938,524,6671505⟩,
  ⟨2796,33,938,560,6671505⟩,
  ⟨2990,35,938,598,6671505⟩,
  ⟨3190,37,938,637,6671505⟩,
  ⟨3399,39,938,678,6671505⟩,
  ⟨3619,42,938,721,6671505⟩,
  ⟨3849,44,938,766,6671505⟩,
  ⟨4000,46,938,805,6671505⟩]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem rays472 : Panel.testAll true 6 (472/1000) 1 rows472 = true := by
  decide +kernel
end Loss
end

section
noncomputable section
namespace Loss
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {s c K v z t u a b : ℚ} {i j k x y : ℕ} {d e : Word}
structure Rails (a b t : ℚ) : Prop where
  step : 2/3-6*Estimate.err ≤ t
  r387 : 387/1000+η*(a+b) ≤ t
  r390 : 6 ≤ a+b → 390/1000+η*(a+b) ≤ t
  r397 : 7 ≤ a+b → 397/1000+η*(a+b) ≤ t
  r403 : 8 ≤ a+b → 403/1000+η*(a+b) ≤ t
  r407 : 10 ≤ a+b → 407/1000+η*(a+b) ≤ t
  r453 : 453/1000+σ*max a b ≤ t
  r463 : 4 ≤ max a b → 463/1000+σ*max a b ≤ t
  r468 : 5 ≤ max a b → 468/1000+σ*max a b ≤ t
  r472 : 6 ≤ max a b → 472/1000+σ*max a b ≤ t
theorem rails_model (m : Model d x y v) :
    Rails (Estimate.wait d x) (Estimate.wait d y) (gain d x y) := by
  have p := wait_low m.valid.t m.valid.px
  have q := wait_low m.valid.t m.valid.py
  obtain ⟨i,e,g⟩ : ∃ i, (i=x ∨ i=y) ∧ max (Estimate.wait d x) (Estimate.wait d y) =
      Estimate.wait d i := by
    rcases le_total (Estimate.wait d x) (Estimate.wait d y) with l|l
    · exact ⟨y,.inr rfl,max_eq_right l⟩
    · exact ⟨x,.inl rfl,max_eq_left l⟩
  constructor
  · exact m.two_thirds
  · exact Panel.all (solo:=false) m (i:=x) (.inl rfl)
      (by simp only [Ticket.demand,ite_false,Bool.false_eq_true];linarith [le_max_left (Estimate.wait d x) (Estimate.wait d y)]) (by norm_num) _ rays387 m.top
  · intro h
    exact Panel.all (solo:=false) m (i:=x) (.inl rfl)
      h (by norm_num) _ rays390 m.top
  · intro h
    exact Panel.all (solo:=false) m (i:=x) (.inl rfl)
      h (by norm_num) _ rays397 m.top
  · intro h
    exact Panel.all (solo:=false) m (i:=x) (.inl rfl)
      h (by norm_num) _ rays403 m.top
  · intro h
    exact Panel.all (solo:=false) m (i:=x) (.inl rfl)
      h (by norm_num) _ rays407 m.top
  · rw [g]
    exact Panel.all (solo:=true) m e
      (by simp only [Ticket.demand,ite_true];linarith [le_max_left (Estimate.wait d x) (Estimate.wait d y)]) (by norm_num) _ rays453 m.top
  · rw [g]
    intro h
    exact Panel.all (solo:=true) m e
      h (by norm_num) _ rays463 m.top
  · rw [g]
    intro h
    exact Panel.all (solo:=true) m e
      h (by norm_num) _ rays468 m.top
  · rw [g]
    intro h
    exact Panel.all (solo:=true) m e
      h (by norm_num) _ rays472 m.top
theorem rails_comp (t : Topological d) (p : down d y x = true) :
    Rails (Estimate.wait d x) (Estimate.wait d y) (gain d x y) := by
  have r : 1 ≤ gain d x y := (Estimate.stronger t p).1
  have g : max (Estimate.wait d x) (Estimate.wait d y) ≤ gain d x y :=
    max_le (early_comparable t p) (late_comparable t p)
  constructor <;> try intro
  all_goals try unfold η
  all_goals try unfold σ
  all_goals try unfold Estimate.err
  all_goals linarith only [r,g,early_comparable t p,late_comparable t p]
theorem rails (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d)
    (l : x < y) (g : y < d.length) :
    Rails (Estimate.wait d x) (Estimate.wait d y) (gain d x y) := by
  cases h : down d y x with
  | true => exact rails_comp t h
  | false =>
    obtain ⟨_,m⟩ := model ks t q ⟨l,g,h⟩
    exact rails_model m
theorem wait_both (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d)
    (p : Rank.Parallel d x y) :
    387/1000+147/2000*(Estimate.wait d x+Estimate.wait d y) ≤ Estimate.h d y-Estimate.h d x :=
  (rails ks t q p.1 p.2.1).r387
theorem wait_one (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d)
    (p : Rank.Parallel d x y) (e : i=x ∨ i=y) :
    453/1000+469/5000*Estimate.wait d i ≤ Estimate.h d y-Estimate.h d x := by
  have z := (rails ks t q p.1 p.2.1).r453
  unfold σ Gaps.gain at z
  rcases e with h|h
  · subst i;linarith only [z,le_max_left (Estimate.wait d x) (Estimate.wait d y)]
  · subst i;linarith only [z,le_max_right (Estimate.wait d x) (Estimate.wait d y)]
end Loss
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot
variable {d w e : Word} {a b c i j k x y z : ℕ}
structure Band where
  l : ℕ
  r : ℕ
  deriving Repr, DecidableEq
variable {A B C : Band}
def ok (A B : Band) := A.r+1 ≠ B.l ∧ B.r+1 ≠ A.l
def Legal (A B C : Band) := A.l ≤ A.r ∧ B.l ≤ B.r ∧ C.l ≤ C.r ∧ ok A B ∧ ok A C ∧ ok B C
theorem ok.symm (p : ok A B) : ok B A := ⟨p.2,p.1⟩
theorem Legal.flip (p : Legal A B C) : Legal B A C := by
  obtain ⟨x,y,z,h,k,f⟩ := p
  exact ⟨y,x,z,h.symm,f,k⟩
theorem Legal.rot (p : Legal A B C) : Legal C A B := by
  obtain ⟨x,y,z,h,k,f⟩ := p
  exact ⟨z,x,y,k.symm,f.symm,h⟩
def span (A : Band) := A.r-A.l
def weight (A B C : Band) := span A + span B + span C
def top (A B C : Band) := max (max A.r B.r) C.r
abbrev spots (A : Band) := Icc A.l A.r
def crosses (A : Band) (i : ℕ) := A.l ≤ i ∧ i < A.r
def fresh (A : Band) (i : ℕ) := A.r ≠ i ∧ A.l ≠ i+1
def openAt (A B C : Band) (i : ℕ) := fresh A i ∧ fresh B i ∧ fresh C i
theorem openAt.flip (p : openAt A B C i) : openAt B A C i :=
  ⟨p.2.1,p.1,p.2.2⟩
theorem openAt.rot (p : openAt A B C i) : openAt C A B i :=
  ⟨p.2.2,p.1,p.2.1⟩
abbrev small (A : Band) (i : ℕ) : Band := ⟨A.l,i⟩
abbrev large (A : Band) (i : ℕ) : Band := ⟨i+1,A.r⟩
theorem divide (p : Legal A B C) (o : openAt A B C i) (h : crosses A i) :
    Legal (small A i) B C ∧ Legal (large A i) B C := by
  obtain ⟨_,b,c,⟨u,v⟩,⟨w,z⟩,g⟩ := p
  obtain ⟨_,⟨l,r⟩,⟨s,t⟩⟩ := o
  exact ⟨⟨h.1,b,c,⟨Ne.symm r,v⟩,⟨Ne.symm t,z⟩,g⟩,
    ⟨h.2,b,c,⟨u,show B.r+1 ≠ i+1 by omega⟩,⟨w,show C.r+1 ≠ i+1 by omega⟩,g⟩⟩
theorem split_sum (h : crosses A i) (f : ℕ → ℤ) :
    ∑ j ∈ spots A, f j =
    (∑ j ∈ spots (small A i), f j) + ∑ j ∈ spots (large A i), f j := by
  obtain ⟨l,r⟩ := h
  have d : Disjoint (spots (small A i)) (spots (large A i)) := by
    rw [disjoint_left]
    simp only [spots,mem_Icc]
    intros;omega
  rw [← sum_union d]
  congr 1
  ext j
  simp only [mem_union,spots,mem_Icc]
  omega
abbrev Rule := ℕ → ℕ → ℕ → ℤ
def evaluate (F : Rule) (A B C : Band) : ℤ :=
  ∑ i ∈ spots A, ∑ j ∈ spots B, ∑ k ∈ spots C, F i j k
theorem splitA (F : Rule) (h : crosses A i) : evaluate F A B C =
    evaluate F (small A i) B C + evaluate F (large A i) B C := split_sum h _
theorem splitB (F : Rule) (h : crosses B i) : evaluate F A B C =
    evaluate F A (small B i) C + evaluate F A (large B i) C := by
  unfold evaluate
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => split_sum h _
theorem splitC (F : Rule) (h : crosses C i) : evaluate F A B C =
    evaluate F A B (small C i) + evaluate F A B (large C i) := by
  unfold evaluate
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [← sum_add_distrib];exact sum_congr rfl fun _ _ => split_sum h _
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot
variable {A B C : Band} {F : Rule} {i j k x y z : ℕ}
def zone (i x : ℕ) := x+2 ≤ i ∨ i+2 ≤ x ∨ i=0 ∧ 0<x
def clear (i : ℕ) (A : Band) := A.r+2 ≤ i ∨ i+2 ≤ A.l ∨ i=0 ∧ 0<A.l
def lower (i x : ℕ) := if i≤x then x-1 else x
def slide (i : ℕ) (A : Band) : Band := ⟨lower i A.l,lower i A.r⟩
def Invariant (F : Rule) : Prop :=
  ∀ ⦃i x y z : ℕ⦄, zone i x → zone i y → zone i z →
    F (lower i x) (lower i y) (lower i z) = F x y z
theorem clear.zone_of (p : clear i A) (m : x ∈ spots A) : zone i x := by
  rw [spots,mem_Icc] at m
  unfold clear at p; unfold zone;omega
theorem clear.shift (p : clear i A) (g : A.l ≤ A.r) :
    (slide i A).l ≤ (slide i A).r ∧ span (slide i A) = span A := by
  simp only [slide,lower,span]
  unfold clear at p
  repeat' first | omega | split
theorem shift_ok (p : clear i A) (q : clear i B) (a : A.l ≤ A.r) (b : B.l ≤ B.r)
    (g : ok A B) : ok (slide i A) (slide i B) := by
  unfold ok at *
  simp only [slide,lower]
  unfold clear at p q
  repeat' first | omega | split
theorem shift_legal (p : clear i A) (q : clear i B) (r : clear i C) (h : Legal A B C) :
    Legal (slide i A) (slide i B) (slide i C) ∧
    weight (slide i A) (slide i B) (slide i C) = weight A B C := by
  obtain ⟨l,m,n,a,b,c⟩ := h
  obtain ⟨x,xe⟩ := p.shift l
  obtain ⟨y,ye⟩ := q.shift m
  obtain ⟨z,ze⟩ := r.shift n
  exact ⟨⟨x,y,z,shift_ok p q l m a,shift_ok p r l n b,shift_ok q r m n c⟩,
    by rw [weight,xe,ye,ze];rfl⟩
theorem shift_top (h : i < top A B C) :
    top (slide i A) (slide i B) (slide i C) < top A B C := by
  unfold top at *
  simp only [slide,lower]
  repeat' first | omega | split
theorem shift_sum (p : clear i A) (g : A.l ≤ A.r) (f : ℕ → ℤ) :
    (∑ x ∈ spots (slide i A), f x) = ∑ x ∈ spots A, f (lower i x) := by
  symm
  refine sum_bij (fun x _ => lower i x) ?_ ?_ ?_ ?_
  · intro x m
    simp only [spots,slide,mem_Icc,lower] at m ⊢
    unfold clear at p
    repeat' first | omega | split
  · intro x m y n h
    simp only [spots,mem_Icc] at m n
    unfold clear at p
    unfold lower at h
    split at h <;> split at h <;> omega
  · intro y n
    simp only [spots,slide,mem_Icc,lower] at n
    unfold clear at p
    by_cases h : A.r+2 ≤ i
    · exact ⟨y,by simp only [spots,mem_Icc];split at n <;> split at n <;> omega,
        by unfold lower;split at n <;> split at n <;> split <;> omega⟩
    · exact ⟨y+1,by simp only [spots,mem_Icc];split at n <;> split at n <;> omega,
        by unfold lower;split at n <;> split at n <;> split <;> omega⟩
  · intros;rfl
theorem evaluate_slide (m : Invariant F) (h : Legal A B C)
    (p : clear i A) (q : clear i B) (r : clear i C) :
    evaluate F (slide i A) (slide i B) (slide i C) = evaluate F A B C := by
  obtain ⟨l,u,v,_⟩ := h
  unfold evaluate
  rw [shift_sum p l]
  apply sum_congr rfl
  intro x a
  rw [shift_sum q u]
  apply sum_congr rfl
  intro y b
  rw [shift_sum r v]
  exact sum_congr rfl (fun z c => m (p.zone_of a) (q.zone_of b) (r.zone_of c))
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot
variable {A B C : Band} {F : Rule} {i j k x y z : ℕ}
def tight (A B C : Band) (i : ℕ) :=
  openAt A B C i → ¬ crosses A i ∧ ¬ crosses B i ∧ ¬ crosses C i ∧
    (A.r+1=i ∨ B.r+1=i ∨ C.r+1=i)
def starts (A B C : Band) := A.l=0 ∨ B.l=0 ∨ C.l=0
theorem clear_of (p : fresh A i) (q : ¬crosses A i) (h : A.r+1 ≠ i) :
    clear i A := by
  unfold fresh at p; unfold crosses at q;unfold clear;omega
theorem two_left (x y z i : ℕ) (h : i ∈ ({x,y,z} : Finset ℕ)) :
    #(({x,y,z} : Finset ℕ).erase i) ≤ 2 := by
  have v := card_erase_add_one h
  have a := card_insert_le x ({y,z} : Finset ℕ)
  have b := card_insert_le y ({z} : Finset ℕ)
  rw [card_singleton] at b
  omega
theorem extent (p : starts A B C) (h : ∀ i < top A B C, tight A B C i) :
    top A B C ≤ 6 := by
  let L : Finset ℕ := {A.l,B.l,C.l}
  let R : Finset ℕ := {A.r,B.r,C.r}
  let M := top A B C
  have m : M ∈ R := by
    simp only [M,R,mem_insert,mem_singleton,top]
    omega
  have n : 0 ∈ L := by
    unfold starts at p
    simp only [L,mem_insert,mem_singleton]
    omega
  let U := R.erase M
  let W := (L.erase 0).image (fun x => x-1)
  let V := U.image Nat.succ
  have a : #U ≤ 2 := two_left _ _ _ _ m
  have b : #V ≤ 2 := le_trans card_image_le a
  have c : #W ≤ 2 := le_trans card_image_le (two_left _ _ _ _ n)
  have l : range M ⊆ U ∪ V ∪ W := by
    intro i f
    have g := mem_range.mp f
    rw [mem_union,mem_union]
    by_cases q : i ∈ R
    · exact .inl (.inl (mem_erase.mpr ⟨g.ne,q⟩))
    by_cases u : i+1 ∈ L
    · exact .inr (mem_image.mpr ⟨i+1,mem_erase.mpr ⟨by omega,u⟩,rfl⟩)
    have z : openAt A B C i := by
      simp only [L,R,mem_insert,mem_singleton] at q u
      unfold openAt fresh;omega
    have y := (h i g z).2.2.2
    exact .inl (.inr (mem_image.mpr ⟨i-1,mem_erase.mpr ⟨by omega,by
      simp only [R,mem_insert,mem_singleton];omega⟩,by omega⟩))
  have g := card_le_card l
  rw [card_range] at g
  change M ≤ 6
  have z := card_union_le U V
  have e := card_union_le (U ∪ V) W
  omega
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot
variable {A B C : Band} {F : Rule} {i j k x y z : ℕ}
def Short (F : Rule) : Prop :=
  ∀ A B C, Legal A B C → starts A B C → top A B C ≤ 6 →
    (∀ i < top A B C, tight A B C i) → 0 ≤ evaluate F A B C
theorem initial (p : Legal A B C) (h : ¬ starts A B C) :
    clear 0 A ∧ clear 0 B ∧ clear 0 C ∧ 0 < top A B C := by
  obtain ⟨l,m,n,_⟩ := p
  unfold starts at h
  unfold clear top
  omega
theorem splits (F : Rule) (p : Legal A B C)
    (ih : ∀ X Y Z, Legal X Y Z → weight X Y Z < weight A B C → 0 ≤ evaluate F X Y Z)
    (v : evaluate F A B C < 0) (o : openAt A B C i) :
    ¬ crosses A i ∧ ¬ crosses B i ∧ ¬ crosses C i := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨l,r⟩ := divide p o h
    rw [splitA F h] at v
    unfold crosses at h
    exact (not_lt.mpr (add_nonneg (ih _ _ _ l (by unfold weight span;dsimp;omega))
      (ih _ _ _ r (by unfold weight span;dsimp;omega)))) v
  · obtain ⟨l,r⟩ := divide p.flip o.flip h
    rw [splitB F h] at v
    unfold crosses at h
    exact (not_lt.mpr (add_nonneg (ih _ _ _ l.flip (by unfold weight span;dsimp;omega))
      (ih _ _ _ r.flip (by unfold weight span;dsimp;omega)))) v
  · obtain ⟨l,r⟩ := divide p.rot o.rot h
    rw [splitC F h] at v
    unfold crosses at h
    exact (not_lt.mpr (add_nonneg (ih _ _ _ l.rot.rot (by unfold weight span;dsimp;omega))
      (ih _ _ _ r.rot.rot (by unfold weight span;dsimp;omega)))) v
theorem compress (w : Invariant F) (z : Short F) (p : Legal A B C) :
    0 ≤ evaluate F A B C := by
  suffices ∀ n X Y Z, Legal X Y Z → weight X Y Z = n → 0 ≤ evaluate F X Y Z from
    this _ _ _ _ p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    suffices ∀ m X Y Z, Legal X Y Z → weight X Y Z = n → top X Y Z = m →
      0 ≤ evaluate F X Y Z from fun _ _ _ h g => this _ _ _ _ h g rfl
    intro m
    induction m using Nat.strongRecOn with
    | ind m inner =>
      intro X Y Z h g f
      by_contra! v
      have impossible {i} (a : clear i X) (b : clear i Y) (c : clear i Z)
          (l : i < top X Y Z) : False := by
        obtain ⟨l₁,l₂⟩ := shift_legal a b c h
        have k := inner _ (lt_of_lt_of_eq (shift_top l) f) _ _ _ l₁ (l₂.trans g) rfl
        rw [evaluate_slide w h a b c] at k
        exact (not_lt.mpr k) v
      have b : starts X Y Z := by
        by_contra q
        obtain ⟨x,y,z,t⟩ := initial h q
        exact impossible x y z t
      have a (i) (l : i < top X Y Z) : tight X Y Z i := by
        intro o
        obtain ⟨r,s,t⟩ := splits F h (fun _ _ _ k y => ih _ (lt_of_lt_of_eq y g)
          _ _ _ k rfl) v o
        refine ⟨r,s,t,?_⟩
        by_contra! u
        exact impossible (clear_of o.1 r u.1) (clear_of o.2.1 s u.2.1)
          (clear_of o.2.2 t u.2.2) l
      exact (not_lt.mpr (z X Y Z h b (extent b a) a)) v
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot
variable {A B C : Band} {F : Rule} {i j k x y z : ℕ}
def indices (A : Band) := List.range' A.l (A.r+1-A.l)
def quick (F : Rule) (A B C : Band) : ℤ :=
  ((indices A).map (fun i => ((indices B).map (fun j =>
    ((indices C).map (fun k => F i j k)).sum)).sum)).sum
theorem rangeEq (A : Band) : (indices A).toFinset = spots A := by
  ext i
  simp only [spots,mem_Icc,List.mem_toFinset,indices,List.mem_range',one_mul]
  constructor
  · rintro ⟨j,l,g⟩; omega
  · intro l
    exact ⟨i-A.l,by omega,by omega⟩
theorem eval_eq (F : Rule) (A B C : Band) : evaluate F A B C = quick F A B C := by
  have g (a : Band) (f : ℕ → ℤ) :
      ∑ i ∈ spots a, f i = ((indices a).map f).sum := by
    rw [← rangeEq]
    exact List.sum_toFinset f (List.nodup_range' _)
  simp only [evaluate,g,quick]
def bands : List Band := (List.range 7).flatMap fun r =>
  (List.range (r+1)).map fun l => ⟨l,r⟩
theorem listed (a : A.l ≤ A.r) (b : A.r ≤ 6) : A ∈ bands := by
  rw [bands,List.mem_flatMap]
  exact ⟨A.r,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨A.l,List.mem_range.mpr (by omega),rfl⟩⟩
instance (A B : Band) : Decidable (ok A B) := by unfold ok;infer_instance
instance (A B C : Band) : Decidable (starts A B C) := by unfold starts;infer_instance
instance (A B C : Band) (i : ℕ) : Decidable (tight A B C i) := by
  unfold tight openAt fresh crosses;infer_instance
def admissibleRow (A B C : Band) : Bool :=
  decide (starts A B C) && decide (ok A B) && decide (ok A C) && decide (ok B C) &&
  (List.range (top A B C)).all (fun i => decide (tight A B C i))
def test (G : Band → Band → Band → Bool) : Bool :=
  bands.all (fun A => bands.all fun B => bands.all (fun C => !admissibleRow A B C || G A B C))
theorem test_sound {G : Band → Band → Band → Bool} (h : test G = true)
    (w : ∀ A B C, G A B C = true → 0 ≤ quick F A B C) : Short F := by
  intro A B C p q g a
  obtain ⟨b₁,b₂,b₃,f₁,f₂,f₃⟩ := p
  unfold top at g
  simp only [test,List.all_eq_true] at h
  specialize h A (listed b₁ (by omega)) B (listed b₂ (by omega)) C (listed b₃ (by omega))
  have r : admissibleRow A B C = true := by
    simp only [admissibleRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
    exact ⟨⟨⟨⟨q,f₁⟩,f₂⟩,f₃⟩,a⟩
  rw [r,Bool.not_true,Bool.false_or] at h
  rw [eval_eq]
  exact w _ _ _ h
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot
variable {A B C : Band} {F : Rule} {i j k x y z : ℕ}
structure Table where
  a : ℤ
  b : ℤ
  c : ℤ
  high : ℤ
  neg : ℤ
  deriving Repr
def Table.score (t : Table) (i j : ℕ) : ℤ :=
  match min 4 (j-i) with
  | 0 => t.neg
  | 1 => t.a
  | 2 => t.b
  | 3 => t.c
  | _ => t.high
def useRow (p q : Table) (i j k : ℕ) : ℤ := p.score i j + q.score j k
def shuffle (F : Rule) (i j k : ℕ) : ℤ :=
  (if i≤j ∧ j≤k then F i (j+1) (k+2) else 0)+
  (if i≤k ∧ k≤j then F i (j+2) (k+1) else 0)+
  (if j ≤ i ∧ i≤k then F (i+1) j (k+2) else 0)+
  (if j≤k ∧ k ≤ i then F (i+2) j (k+1) else 0)+
  (if k ≤ i ∧ i≤j then F (i+1) (j+2) k else 0)+
  (if k≤j ∧ j ≤ i then F (i+2) (j+1) k else 0)
theorem order_lower (_p : zone i x) (q : zone i y) :
    lower i x ≤ lower i y ↔ x ≤ y := by
  unfold zone at q
  unfold lower
  split <;> split <;> omega
theorem score_lower (t : Table) (p : zone i x) (q : zone i y) {a b : ℕ}
    (h : x≤y ∧ a<b ∨ y≤x ∧ b<a) :
    t.score (lower i x+a) (lower i y+b) = t.score (x+a) (y+b) := by
  have g : min 4 (lower i y+b-(lower i x+a)) = min 4 (y+b-(x+a)) := by
    unfold zone at p q
    unfold lower
    split <;> split <;> omega
  rw [Table.score,Table.score,g]
theorem shuffle_invariant (s t : Table) : Invariant (shuffle (useRow s t)) := by
  intro i x y z p q r
  have g {a b c : ℕ} (a₁ : x≤y ∧ a<b ∨ y≤x ∧ b<a) (a₂ : y≤z ∧ b<c ∨ z≤y ∧ c<b) :
      useRow s t (lower i x+a) (lower i y+b) (lower i z+c) =
        useRow s t (x+a) (y+b) (z+c) := by
    rw [useRow,useRow,score_lower s p q a₁,score_lower t q r a₂]
  simp only [shuffle,order_lower p q,order_lower p r,order_lower q p,
    order_lower q r,order_lower r p,order_lower r q]
  iterate 5 first | apply congrArg₂ (·+·)
  · split
    · exact g (a:=0) (b:=1) (c:=2) (by omega) (by omega)
    · rfl
  · split
    · exact g (a:=0) (b:=2) (c:=1) (by omega) (by omega)
    · rfl
  · split
    · exact g (a:=1) (b:=0) (c:=2) (by omega) (by omega)
    · rfl
  · split
    · exact g (a:=2) (b:=0) (c:=1) (by omega) (by omega)
    · rfl
  · split
    · exact g (a:=1) (b:=2) (c:=0) (by omega) (by omega)
    · rfl
  · split
    · exact g (a:=2) (b:=1) (c:=0) (by omega) (by omega)
    · rfl
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {d w e : Word} {a b c i j k x y z : ℕ}
def liftAt (i : ℕ) (f : ℕ → ℚ) (k : ℕ) :=
  (if k ≤ i then f k else 0)+(if i≤k then f (k+1) else 0)
def third (F : Rule) (i j k : ℕ) :=
  (F (jump k (jump j i)) (jump k j) k:ℚ)
def branch (F : Rule) (i j k : ℕ) := liftAt i (liftAt j (third F i j)) k
def triple (F : Rule) (i j k : ℕ) := liftAt i (fun r => branch F i r k) j
theorem before (F : Rule) (h : j ≤ i) (k : ℕ) :
    branch F i j k =
    (if k≤j then (F (i+2) (j+1) k:ℚ) else 0)+
    (if j≤k ∧ k ≤ i then (F (i+2) j (k+1):ℚ) else 0)+
    (if i≤k then (F (i+1) j (k+2):ℚ) else 0) := by
  unfold branch liftAt third jump
  simp only [if_neg (not_lt.mpr h)]
  rcases lt_trichotomy i k with l|l|l <;> rcases lt_trichotomy j k with f|f|f <;>
    first | omega | (simp (disch := omega) only [if_pos,if_neg,zero_add,add_zero])
theorem after (F : Rule) (h : i≤j) (k : ℕ) :
    branch F i (j+1) k =
    (if k ≤ i then (F (i+1) (j+2) k:ℚ) else 0)+
    (if i≤k ∧ k≤j then (F i (j+2) (k+1):ℚ) else 0)+
    (if j≤k then (F i (j+1) (k+2):ℚ) else 0) := by
  unfold branch liftAt third jump
  simp only [if_pos (show i<j+1 by omega)]
  rcases lt_trichotomy i k with l|l|l <;> rcases lt_trichotomy j k with f|f|f <;>
    first | omega | (simp (disch := omega) only [if_pos,if_neg,zero_add,add_zero])
  ring1
theorem shuffle_eq (F : Rule) (i j k : ℕ) : triple F i j k = (shuffle F i j k : ℚ) := by
  rw [triple,liftAt,shuffle]
  push_cast
  by_cases a : j ≤ i
  all_goals try rw [if_pos a,before F a]
  all_goals try rw [if_neg a]
  all_goals by_cases b : i≤j
  all_goals try rw [if_pos b,after F b]
  all_goals try rw [if_neg b]
  all_goals simp only [ite_and]
  all_goals split_ifs <;> first | omega | ring1
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {d w e : Word} {a b c i j k x y z : ℕ}
structure SetUp (d : Word) (a b c : ℕ) : Prop where
  ab : Valid d a b
  ac : Valid d a c
  bc : Valid d b c
abbrev exterior (d : Word) (a b c : ℕ) :=
  laws (edge d) ((((points d).erase c).erase b).erase a)
abbrev sites (d : Word) (x : ℕ) (e : Word) : Band := ⟨lo d x e,hi d x e⟩
theorem sep_any (u : Valid d x y) (m : e.Nodup) : hi d x e + 1 ≠ lo d y e := by
  intro h
  obtain ⟨i,b,q,g⟩ := reaches (p:=down d y) m h.symm
  have r : e.findIdx (up d x) < e.length := by
    change hi d x e < e.length
    rw [← g];exact List.idxOf_lt_length_of_mem b
  have z : up d x e[e.findIdx (up d x)] = true := List.findIdx_getElem
  change e.idxOf i = e.findIdx (up d x) at g
  simp only [← g,List.getElem_idxOf] at z
  have eq : down d y x = true := (strict u.t).trans z q
  simp [u.a] at eq
theorem valid_sites (s : SetUp d a b c) (m : e ∈ exterior d a b c) :
    Legal (sites d a e) (sites d b e) (sites d c e) :=
  ⟨nonzero_window s.ab.t m _,nonzero_window s.ab.t m _,nonzero_window s.ab.t m _,
   ⟨sep_any s.ab (nd m),sep_any s.ab.swap (nd m)⟩,
   ⟨sep_any s.ac (nd m),sep_any s.ac.swap (nd m)⟩,
   ⟨sep_any s.bc (nd m),sep_any s.bc.swap (nd m)⟩⟩
abbrev scoreW (F : Rule) (a b c : ℕ) (w : Word) :=
  (F (w.idxOf a) (w.idxOf b) (w.idxOf c) : ℚ)
theorem expandC (s : SetUp d a b c) (m : e ∈ exterior d a b c) (F : Rule)
    (h : i ∈ interval d a e) (f : j ∈ interval d b (e.insertIdx i a)) :
    (∑ k ∈ interval d c ((e.insertIdx i a).insertIdx j b),
      scoreW F a b c (((e.insertIdx i a).insertIdx j b).insertIdx k c)) =
    ∑ k ∈ interval d c e, branch F i j k := by
  have p := (legal_window.mp h).len
  have q := (legal_window.mp f).len
  have x : a ∉ e := by simp [inside m]
  have y : b ∉ e.insertIdx i a := by
    simp [List.mem_insertIdx p,s.ab.ne.symm,inside m]
  have z : c ∉ (e.insertIdx i a).insertIdx j b := by
    simp [List.mem_insertIdx q,List.mem_insertIdx p,s.ac.ne.symm,s.bc.ne.symm,inside m]
  have u (k : ℕ) (w : k ∈ interval d c ((e.insertIdx i a).insertIdx j b)) :
      scoreW F a b c (((e.insertIdx i a).insertIdx j b).insertIdx k c) = third F i j k := by
    have r := (legal_window.mp w).len
    rw [scoreW,(inserted z r).2,idx_after s.ac.ne r,idx_after s.bc.ne r,
      (inserted y q).2,idx_after s.ab.ne q,(inserted x p).2]
    rfl
  rw [sum_congr rfl u,split_cut s.bc q,split_cut s.ac p]
  rfl
theorem expandB (s : SetUp d a b c) (m : e ∈ exterior d a b c) (F : Rule)
    (h : i ∈ interval d a e) :
    (∑ j ∈ interval d b (e.insertIdx i a),
      ∑ k ∈ interval d c ((e.insertIdx i a).insertIdx j b),
      scoreW F a b c (((e.insertIdx i a).insertIdx j b).insertIdx k c)) =
    ∑ j ∈ interval d b e, ∑ k ∈ interval d c e, (shuffle F i j k : ℚ) := by
  rw [sum_congr rfl (fun _ f => expandC s m F h f),sum_comm,
      sum_comm (s:=interval d b e)]
  apply sum_congr rfl
  intro k _
  rw [split_cut s.ab (legal_window.mp h).len]
  exact sum_congr rfl (fun j _ => shuffle_eq F i j k)
theorem assemble (s : SetUp d a b c) (F : Rule) :
    ∑ w ∈ full d, scoreW F a b c w =
    ∑ e ∈ exterior d a b c, (evaluate (shuffle F) (sites d a e) (sites d b e) (sites d c e):ℚ) := by
  have q : a ∈ ((points d).erase c).erase b := mem_erase.mpr ⟨s.ab.ne,s.ac.old⟩
  rw [sum_slots s.ab.t s.ac.py,general_slots s.ab.t s.bc.old,general_slots s.ab.t q]
  apply sum_congr rfl
  intro e m
  rw [sum_congr rfl (fun i h => expandB s m F h),evaluate]
  simp only [Int.cast_sum]
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot
variable {A B C : Band} {F : Rule} {i j k x y z : ℕ}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
def X1 : Table := ⟨-1,-4,0,4,4⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
def Y1 : Table := ⟨1,-4,0,4,2⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
def X2 : Table := ⟨2,-10,6,22,4⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
def Y2 : Table := ⟨16,-17,1,2,2⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
def X3 : Table := ⟨4,-5,0,4,1⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
def rowOK (A B C : Band) (p q : Table) :=
  decide (0 ≤ quick (shuffle (useRow p q)) A B C)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
def five (A B C : Band) :=
  rowOK A B C X1 Y1 && rowOK A B C Y1 X1 &&
  rowOK A B C X2 Y2 && rowOK A B C Y2 X2 && rowOK A B C X3 X3
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
def checkIndex (r : ℕ) :=
  ((List.range (r+1)).map fun l => Band.mk l r).all fun A =>
    bands.all fun B => bands.all fun C => !admissibleRow A B C || five A B C
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem check_0 : checkIndex 0 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem check_1 : checkIndex 1 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem check_2 : checkIndex 2 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem check_3 : checkIndex 3 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem check_4 : checkIndex 4 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem check_5 : checkIndex 5 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem check_6 : checkIndex 6 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkFive : test five = true := by
  unfold test
  rw [bands,List.all_flatMap]
  change (List.range 7).all checkIndex = true
  rw [show List.range 7 = [0,1,2,3,4,5,6] by rfl]
  simp only [List.all_cons,check_0,check_1,check_2,check_3,check_4,check_5,check_6,
    List.all_nil,Bool.and_self]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem eligible (h : Legal A B C) (p q : Table)
    (r : p=X1 ∧ q=Y1 ∨ p=Y1 ∧ q=X1 ∨ p=X2 ∧ q=Y2 ∨ p=Y2 ∧ q=X2 ∨ p=X3 ∧ q=X3) :
    0 ≤ evaluate (shuffle (useRow p q)) A B C := by
  apply compress (shuffle_invariant p q) _ h
  apply test_sound checkFive
  intro X Y Z e
  simp only [five,Bool.and_eq_true,rowOK,decide_eq_true_eq] at e
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e.1.1.1.1
  · exact e.1.1.1.2
  · exact e.1.1.2
  · exact e.1.2
  · exact e.2
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {d w e : Word} {a b c i j k x y z : ℕ}
def reward (d : Word) (x y : ℕ) (p : Table) :=
  ∑ w ∈ full d, (p.score (w.idxOf x) (w.idxOf y):ℚ)
theorem reward_formula (p : Table) (i j : ℕ) :
    (p.score i j:ℚ) = (p.neg:ℚ)+
      (if i<j then (p.high:ℚ)-p.neg else 0)+
      (if j=i+1 then (p.a:ℚ)-p.high else 0)+
      (if j=i+2 then (p.b:ℚ)-p.high else 0)+
      (if j=i+3 then (p.c:ℚ)-p.high else 0) := by
  rw [Table.score]
  have z : min 4 (j-i)=0 ∨ min 4 (j-i)=1 ∨ min 4 (j-i)=2 ∨ min 4 (j-i)=3 ∨
      min 4 (j-i)=4 := by omega
  rcases z with l|l|l|l|l <;> rw [l] <;> simp (disch:=omega) only
    [if_pos,if_neg] <;> ring
theorem reward_sum (w : Valid d x y) (p : Table) :
    reward d x y p =
    (p.neg:ℚ)*P d x y + p.high*Q d x y +
    ((p.a:ℚ)-p.high)*A d x y + ((p.b:ℚ)-p.high)*rho d x y 1 +
      ((p.c:ℚ)-p.high)*rho d x y 2 := by
  have g : (full d).filter (fun w => w.idxOf x<w.idxOf y) = forward d x y := by
    ext e;rw [mem_forward w,mem_filter]
  unfold reward
  simp only [reward_formula,sum_add_distrib]
  rw [Loss.fee_sum w.t x y 0,Loss.fee_sum w.t x y 1,Loss.fee_sum w.t x y 2,
    rho_contact w,← sum_filter,g,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,size_eq w.t]
  change N d * (p.neg:ℚ)+Q d x y*_ + _ + _ + _ = _
  rw [← partition w];ring
theorem total_reward (s : SetUp d a b c) (p q : Table)
    (r : p=X1 ∧ q=Y1 ∨ p=Y1 ∧ q=X1 ∨ p=X2 ∧ q=Y2 ∨ p=Y2 ∧ q=X2 ∨ p=X3 ∧ q=X3) :
    0 ≤ reward d a b p + reward d b c q := by
  have h : reward d a b p+reward d b c q = ∑ w ∈ full d, scoreW (useRow p q) a b c w := by
    simp only [reward,← sum_add_distrib,scoreW,useRow,Int.cast_add]
  rw [h,assemble s]
  apply sum_nonneg
  intro e m
  exact_mod_cast eligible (valid_sites s m) p q r
theorem lower_moment (w : Valid d x y) :
    4*Q d x y-3*A d x y-2*rho d x y 1-rho d x y 2-M d x y ≤ gain d x y*N d := by
  have g : 0 ≤ rem d x y 4 := sum_nonneg (fun _ _ => by positivity)
  have f := tail_step w.t x y 0
  rw [tail_zero w,rho_contact w] at f
  have h := rem_first w
  rw [rem_step,rem_step _ _ _ (0+1),rem_step _ _ _ (1+1),rem_step _ _ _ (2+1),tail_zero w] at h
  linarith only [h,f,tail_step w.t x y 1,tail_step w.t x y 2,g]
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {d w e : Word} {a b c i j k x y z : ℕ}
variable {p : Table} {m l r v : ℚ}
namespace Table
def f0 (p : Table) (m : ℚ) := (p.a:ℚ)-p.high+3*m
def f1 (p : Table) (m : ℚ) := (p.b:ℚ)-p.high+2*m
def f2 (p : Table) (m : ℚ) := (p.c:ℚ)-p.high+m
def const (p : Table) (m : ℚ) := (p.neg:ℚ)+2*p.high-23*m/4
def poly (p : Table) (m v : ℚ) :=
  p.f0 m*v^2 + p.f1 m*(v^2*(1+v)) + p.f2 m*(v^2*(1+v)^2) + p.const m*v+m
def admissible (p : Table) (m l r : ℚ) : Bool :=
  decide (0 ≤ m ∧ (p.high:ℚ) ≤ 13*m/4 ∧ 0 ≤ p.f0 m ∧ 0 ≤ p.f1 m ∧ 0 ≤ p.f2 m ∧
    0 ≤ l ∧ p.poly m l ≤ 0 ∧ p.poly m r ≤ 0)
theorem convex (a : 0 ≤ p.f0 m) (b : 0 ≤ p.f1 m) (c : 0 ≤ p.f2 m) :
    Loss.Cup (p.poly m) := by
  have g : Loss.Cup (fun v => v^2) := by intro l v r t w h;exact convex_power t w h 2
  have h : Loss.Cup (fun v => v^2*(1+v)) := by simpa using Loss.cup_sq_pow 1
  exact (((g.scale a).add (h.scale b)).add ((Loss.cup_sq_pow 2).scale c)).affine
    (p.const m) m
theorem estimate (w : Model d x y v) (u : p.admissible m l r = true)
    (a : l ≤ v) (b : v ≤ r) :
    reward d x y p + 3*m/4*N d - 3*Estimate.err*(13*m/4-p.high)*N d ≤ m*gain d x y * N d := by
  rw [admissible,decide_eq_true_eq] at u
  obtain ⟨e,f,g,h,i,j,k,z⟩ := u
  have y0 : p.poly m v ≤ 0 := by
    simpa only [zero_mul,add_zero] using (convex g h i).inside
      (m:=0) (n:=0) j a b (by simpa using k) (by simpa using z)
  have f₁ : 2*P d x y ≤ Q d x y + 3*Estimate.err*N d := by
    have r := (div_le_iff₀ (show 0<N d from Estimate.spos w.valid.t)).mp w.small
    rw [Estimate.qdef] at r
    linarith only [r,partition w.valid]
  have f₂ := mul_le_mul_of_nonneg_left f₁ (sub_nonneg.mpr f)
  have f₃ : p.f0 m*A d x y+p.f1 m*rho d x y 1+p.f2 m*rho d x y 2+
      p.const m*P d x y+m*M d x y ≤ 0 := by
    apply le_of_mul_le_mul_left _ w.pos
    have q := w.geom 1
    have t := w.geom 2
    rw [w.rate,pow_one] at q
    rw [w.rate] at t ⊢
    unfold poly at y0
    linarith only [mul_le_mul_of_nonneg_left q (mul_nonneg w.pos.le h),
      mul_le_mul_of_nonneg_left t (mul_nonneg w.pos.le i),
      mul_le_mul_of_nonneg_left w.neg_bound e,mul_nonpos_of_nonpos_of_nonneg y0 w.ppos.le]
  rw [reward_sum w.valid]
  have z := lower_moment w.valid
  rw [← partition w.valid] at z f₂ ⊢
  unfold f0 f1 f2 const at f₃
  linarith only [f₂,f₃,mul_le_mul_of_nonneg_left z e]
end Table
theorem rowX1 : X1.admissible 4 (4/7) 1 = true := by decide +kernel
theorem rowY1 : Y1.admissible 4 (4/9) 1 = true := by decide +kernel
theorem rowX2 : X2.admissible 16 (4/7) 1 = true := by decide +kernel
theorem rowY2 : Y2.admissible 16 (2/7) (4/9) = true := by decide +kernel
theorem rowX3 : X3.admissible 5 (5/12) (4/7) = true := by decide +kernel
end Tri
end
end

section
noncomputable section
namespace Tri
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {d w e : Word} {a b c i j k x y z : ℕ}
variable {p q : Table} {m l r v u : ℚ}
theorem link (d : Word) (a b c : ℕ) : gain d a c = gain d a b + gain d b c := by
  unfold Gaps.gain;ring
theorem combine (s : SetUp d a b c) (h : 0 < m)
    (e : p=X1 ∧ q=Y1 ∨ p=Y1 ∧ q=X1 ∨ p=X2 ∧ q=Y2 ∨ p=Y2 ∧ q=X2 ∨ p=X3 ∧ q=X3)
    (x : reward d a b p + 3*m/4*N d - 3*Estimate.err*(13*m/4-p.high)*N d ≤ m*gain d a b * N d)
    (y : reward d b c q + 3*m/4*N d - 3*Estimate.err*(13*m/4-q.high)*N d ≤ m*gain d b c * N d)
    (cost : 3*m/2 ≤ (p.high:ℚ)+q.high) :
    3/2-15*Estimate.err ≤ gain d a c := by
  apply le_of_mul_le_mul_left _ (mul_pos h (show 0<N d from Estimate.spos s.ab.t))
  rw [link _ _ b]
  have l : 0 ≤ Estimate.err*N d :=
    mul_nonneg (by norm_num [Estimate.err]) (Estimate.spos s.ab.t).le
  linarith only [x,y,total_reward s p q e,mul_le_mul_of_nonneg_right cost l]
theorem big (w : Model d x y v) (l : v ≤ 2/7) : 5/6 ≤ gain d x y := by
  have z : 7/2 ≤ 1/v := (le_div_iff₀ w.pos).mpr (by linarith)
  linarith only [z,w.line]
theorem antichain (x : Model d a b u) (y : Model d b c v) (q : Valid d a c) :
    3/2-15*Estimate.err ≤ gain d a c := by
  have ep : 0 ≤ Estimate.err := by norm_num [Estimate.err]
  have s : SetUp d a b c := ⟨x.valid,q,y.valid⟩
  rcases le_total u (2/7) with e|e
  · rw [link _ _ b];linarith only [ep,big x e,y.two_thirds]
  rcases le_total v (2/7) with f|f
  · rw [link _ _ b];linarith only [ep,big y f,x.two_thirds]
  rcases le_total (4/7) u with r|r
  · rcases le_total (4/9) v with t|t
    · exact combine s (by norm_num : (0:ℚ)<4) (.inl ⟨rfl,rfl⟩)
        (Table.estimate x rowX1 r x.top) (Table.estimate y rowY1 t y.top) (by norm_num [X1,Y1,X2,Y2,X3])
    · exact combine s (by norm_num : (0:ℚ)<16) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
        (Table.estimate x rowX2 r x.top) (Table.estimate y rowY2 f t) (by norm_num [X1,Y1,X2,Y2,X3])
  rcases le_total (4/7) v with t|t
  · rcases le_total (4/9) u with g|g
    · exact combine s (by norm_num : (0:ℚ)<4) (.inr (.inl ⟨rfl,rfl⟩))
        (Table.estimate x rowY1 g x.top) (Table.estimate y rowX1 t y.top) (by norm_num [X1,Y1,X2,Y2,X3])
    · exact combine s (by norm_num : (0:ℚ)<16) (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
        (Table.estimate x rowY2 e g) (Table.estimate y rowX2 t y.top) (by norm_num [X1,Y1,X2,Y2,X3])
  rcases le_total u (5/12) with g|g
  · rw [link _ _ b];linarith only [ep,x.line77 g,y.line73 t]
  rcases le_total v (5/12) with h|h
  · rw [link _ _ b];linarith only [ep,y.line77 h,x.line73 r]
  exact combine s (by norm_num : (0:ℚ)<5) (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))
    (Table.estimate x rowX3 g r) (Table.estimate y rowX3 h t) (by norm_num [X1,Y1,X2,Y2,X3])
theorem triple_bound (ks : KahnSaks) (t : Topological d) (r : Gap.Rare d)
    (i : a < b) (j : b < c) (p : Rank.Parallel d a c) : 3/2-15*Estimate.err ≤ gain d a c := by
  have ep : 0 ≤ Estimate.err := by norm_num [Estimate.err]
  cases h : down d b a with
  | true =>
    have g : 1 ≤ gain d a b := (Estimate.stronger t h).1
    rw [link _ _ b]; linarith only [ep,g,gap_adj ks t r j p.2.1]
  | false =>
    obtain ⟨u,x⟩ := model ks t r ⟨i,j.trans p.2.1,h⟩
    cases z : down d c b with
    | true =>
      have g : 1 ≤ gain d b c := (Estimate.stronger t z).1
      rw [link _ _ b]; linarith only [ep,g,x.two_thirds]
    | false =>
      obtain ⟨v,y⟩ := model ks t r ⟨j,p.2.1,z⟩
      exact antichain x y (Valid.of_pair t p)
end Tri
end
end

section
noncomputable section
namespace Trail
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {d w e : Word} {a b c i j k x y z : ℕ}
def cnt (x y : ℕ) (e : Word) : ℚ := if e.idxOf y<e.idxOf x then 1 else 0
def touch (x y : ℕ) (e : Word) : ℚ := if e.idxOf y=e.idxOf x+1 then 1 else 0
def voteN (d : Word) (x y : ℕ) := ∑ e ∈ full d, cnt x y e
theorem touch_sum (t : Topological d) (x y : ℕ) :
    (∑ e ∈ full d, touch x y e) = rho d x y 0 := by
  rw [rho_eq t];simp [touch,sum_boole]
theorem vote_sum (g : Valid d x y) : voteN d x y = P d x y := by
  unfold voteN cnt
  rw [sum_boole]
  have z : (full d).filter (fun w => w.idxOf y < w.idxOf x) = forward d y x := by
    ext w;rw [mem_forward g.swap,mem_filter]
  rw [z]
theorem vote_zero (t : Topological d) (l : down d y x = true) : voteN d x y = 0 := by
  refine sum_eq_zero fun w m => ?_
  have h := Rank.prior t l ((Gaps.top t).mp m)
  exact if_neg (not_lt.mpr h.le)
theorem vote_le (t : Topological d) (q : Gap.Rare d) (p : x<y) (h : y<d.length) :
    voteN d x y ≤ Estimate.q₀*N d ∧ 3*voteN d x y + rho d x y 0 ≤ 3*Estimate.q₀*N d + rho d y x 0 := by
  cases b : down d y x with
  | false =>
    have u := Valid.of_pair (x:=x) (y:=y) t ⟨p,h,b⟩
    rw [vote_sum u,rho_contact u,rho_back u]
    have z : P d x y ≤ Estimate.q₀*N d := by
      apply (div_le_iff₀ (show 0<N d from Estimate.spos t)).mp
      rw [← odds,inv_odds u]
      exact Estimate.rev_le t q p h
    exact ⟨z,by linarith⟩
  | true =>
    have l : rho d x y 0 ≤ N d := by
      rw [rho_eq t,N,← size_eq t]
      exact_mod_cast Finset.card_filter_le _ _
    rw [vote_zero t b]
    have z : 0 < N d := Estimate.spos t
    unfold Estimate.q₀
    constructor <;> linarith only [z,rho_nn d y x 0,l,rho_nn d x y 0]
theorem rev_le_vote (t : Topological d) (x y : ℕ) :
    rho d y x 0 ≤ voteN d x y := by
  rw [← touch_sum t]
  apply sum_le_sum
  intro e _
  unfold touch cnt
  split_ifs <;> first | omega | norm_num
def hit (d : Word) (i : ℕ) (e : Word) :=
  if 0 < i ∧ i<d.length then touch i (i-1) e else 0
def contact (d : Word) (i : ℕ) := (∑ e ∈ full d, hit d i e)/N d
theorem contacts (t : Topological d) (p : i+1<d.length) :
    contact d (i+1)*N d = rho d (i+1) i 0 := by
  rw [contact,div_mul_cancel₀ _ (Estimate.spos t).ne',← touch_sum t]
  simp [hit,p]
theorem contact_nonneg (t : Topological d) (i : ℕ) : 0 ≤ contact d i := by
  apply div_nonneg _ (Estimate.spos t).le
  apply sum_nonneg
  intro e _
  unfold hit touch
  split_ifs <;> norm_num
theorem contact_le (t : Topological d) (q : Gap.Rare d) (p : i+1 < d.length) :
    contact d (i+1) ≤ Estimate.q₀ := by
  apply le_of_mul_le_mul_right _ (show 0<N d from Estimate.spos t)
  rw [contacts t p]
  linarith only [rev_le_vote t i (i+1),(vote_le t q (Nat.lt_succ_self i) p).1]
theorem fixed_pair (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d) (p : i+1 < d.length) :
    1-5*Estimate.err ≤ gain d i (i+1)+2*contact d (i+1) := by
  cases b : down d (i+1) i with
  | true =>
    have z : 1 ≤ gain d i (i+1) := (Estimate.stronger t b).1
    unfold Estimate.err
    linarith only [z,contact_nonneg t (i+1)]
  | false =>
    obtain ⟨v,m⟩ := model ks t q ⟨Nat.lt_succ_self i,p,b⟩
    have g : contact d (i+1) = v*odds d i (i+1) := by
      apply mul_right_cancel₀ (show N d ≠ 0 from (Estimate.spos t).ne')
      rw [contacts t p,rho_back m.valid,m.rate,mul_assoc,norm_odds t]
    rw [g]
    exact m.coupon.2
end Trail
end
end

section
noncomputable section
namespace Trail
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {d w e : Word} {a b c i j k x y z : ℕ}
theorem neq (m : e ∈ full d) (p : x < d.length) (h : x ≠ y) : e.idxOf x ≠ e.idxOf y := by
  have g : x ∈ e := (inside m).mpr (mem_points.mpr p)
  intro w
  have k := List.idxOf_lt_length_of_mem g
  rw [w] at k
  exact distinct_index g (List.idxOf_lt_length_iff.mp k) h w
theorem exterior_cost (p : a<c) (r : a ≠ b) (s : b ≠ c)
    (l₁ : b ≠ x) (l₂ : c ≠ x) (r₁ : a ≠ y) (r₂ : b ≠ y) (g : x ≠ y) :
    2 - (if b<a then (1:ℚ) else 0) - (if c<b then 1 else 0)
      + (if x=a+1 then 1 else 0) + (if c=y+1 then 1 else 0) ≤ (c:ℚ)-a := by
  have z : a+2 + (if x=a+1 then 1 else 0) + (if c=y+1 then 1 else 0) ≤
      c+(if b<a then 1 else 0)+(if c<b then 1 else 0) := by
    split_ifs <;> omega
  have w : (a:ℚ)+2 + (if x=a+1 then 1 else 0) + (if c=y+1 then 1 else 0) ≤
      c+(if b<a then 1 else 0)+(if c<b then 1 else 0) := by exact_mod_cast z
  linarith only [w]
theorem interior_cost (p : a<c) (r : a ≠ b) (s : b ≠ c) :
    4 - (3*(if b<a then (1:ℚ) else 0)+(if b=a+1 then 1 else 0)) -
      (3*(if c<b then 1 else 0)+(if c=b+1 then 1 else 0)) ≤ (c:ℚ)-a := by
  have z : a+4 ≤ c+(3*(if b<a then 1 else 0)+(if b=a+1 then 1 else 0))+
      (3*(if c<b then 1 else 0)+(if c=b+1 then 1 else 0)) := by
    split_ifs <;> omega
  have w : (a:ℚ)+4 ≤ c+(3*(if b<a then 1 else 0)+(if b=a+1 then 1 else 0))+
      (3*(if c<b then 1 else 0)+(if c=b+1 then 1 else 0)) := by exact_mod_cast z
  linarith only [w]
theorem outside (t : Topological d) (g : down d (i+2) i = true) (m : e ∈ full d) :
    2 - cnt i (i+1) e - cnt (i+1) (i+2) e + hit d i e + hit d (i+3) e ≤ D i (i+2) e := by
  have h := (down_small t g).1
  have p := Rank.prior t g ((Gaps.top t).mp m)
  have w := exterior_cost (x:=e.idxOf (i-1)) (y:=e.idxOf (i+3)) (b:=e.idxOf (i+1))
    p (neq m (by omega) (by omega)) (neq m (by omega) (by omega))
    (neq m (by omega) (by omega)) (neq m (by omega) (by omega))
    (neq m (by omega) (by omega)) (neq m (by omega) (by omega)) (neq m (by omega) (by omega))
  refine le_trans (add_le_add (add_le_add_right ?_ _) ?_) w
  · rw [hit]
    split
    · exact le_rfl
    · split <;> norm_num
  · rw [hit]
    split
    · exact le_rfl
    · split <;> norm_num
theorem inside_cost (t : Topological d) (g : down d (i+2) i = true) (m : e ∈ full d) :
    4 - (3*cnt i (i+1) e+touch i (i+1) e) -
      (3*cnt (i+1) (i+2) e+touch (i+1) (i+2) e) ≤ D i (i+2) e := by
  have h := (down_small t g).1
  exact interior_cost (b:=e.idxOf (i+1))
    (Rank.prior t g ((Gaps.top t).mp m)) (neq m (by omega) (by omega)) (neq m (by omega) (by omega))
end Trail
end
end

section
noncomputable section
namespace Trail
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {d w e : Word} {a b c i j k x y z : ℕ}
theorem left_comp (t : Topological d) (q : Gap.Rare d) (g : down d (i+2) i = true) :
    4/3-2*Estimate.err + contact d i + contact d (i+3) ≤ gain d i (i+2) := by
  have h := (down_small t g).1
  have k := sum_le_sum (s:=full d) (fun _ m => outside t g m)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    total_D t,← norm_gain t,size_eq t] at k
  change N d*2-voteN d i (i+1)-voteN d (i+1) (i+2)+ _ + _ ≤ _ at k
  apply le_of_mul_le_mul_right _ (show 0<N d from Estimate.spos t)
  rw [contact,contact,add_mul,add_mul,div_mul_cancel₀ _ (Estimate.spos t).ne',
    div_mul_cancel₀ _ (Estimate.spos t).ne']
  linarith only [congrArg (fun x => x * N d) Estimate.qdef,k,(vote_le t q (Nat.lt_succ_self i) (by omega)).1,
    (vote_le t q (Nat.lt_succ_self (i+1)) h).1]
theorem right_comp (t : Topological d) (q : Gap.Rare d) (g : down d (i+2) i = true) :
    2-6*Estimate.err - contact d (i+1) - contact d (i+2) ≤ gain d i (i+2) := by
  have h := (down_small t g).1
  have k := sum_le_sum (s:=full d) (fun _ m => inside_cost t g m)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,touch_sum t,touch_sum t,sum_const,nsmul_eq_mul,total_D t,
    ← norm_gain t,size_eq t] at k
  change N d*4-(3*voteN d i (i+1)+_)-(3*voteN d (i+1) (i+2)+_) ≤ _ at k
  apply le_of_mul_le_mul_right _ (show 0<N d from Estimate.spos t)
  rw [sub_mul,sub_mul,contacts t (by omega),contacts t h]
  linarith only [congrArg (fun x => x * N d) Estimate.qdef,k,(vote_le t q (Nat.lt_succ_self i) (by omega)).2,
    (vote_le t q (Nat.lt_succ_self (i+1)) h).2]
def rebate (d : Word) (i : ℕ) := max (1/12-contact d i) 0
theorem rebate_le (t : Topological d) (i : ℕ) : rebate d i ≤ 1/12 := by
  exact max_le (by linarith only [contact_nonneg t i]) (by norm_num)
theorem rebate_nn (d : Word) (i : ℕ) : 0 ≤ rebate d i := le_max_right _ _
theorem rebate_min (d : Word) (i : ℕ) : 1/12-contact d i ≤ rebate d i := le_max_left _ _
theorem comp (t : Topological d) (q : Gap.Rare d) (g : down d (i+2) i = true) :
    3/2-15*Estimate.err + rebate d (i+1)+rebate d (i+2)-rebate d i-rebate d (i+3) ≤ gain d i (i+2) := by
  have h := (down_small t g).1
  have ep : 0 ≤ Estimate.err := by norm_num [Estimate.err]
  have l := right_comp t q g
  rcases le_total (contact d (i+1)) (1/12) with a|a
  · rw [rebate,max_eq_left (sub_nonneg.mpr a)]
    linarith only [ep,Estimate.qdef,l,contact_le t q h,rebate_le t (i+2),rebate_nn d i,rebate_nn d (i+3)]
  rw [rebate,max_eq_right (sub_nonpos.mpr a)]
  rcases le_total (contact d (i+2)) (1/12) with b|b
  · rw [rebate,max_eq_left (sub_nonneg.mpr b)]
    linarith only [ep,Estimate.qdef,l,contact_le t q (by omega : i+1<d.length),rebate_nn d i,rebate_nn d (i+3)]
  rw [rebate,max_eq_right (sub_nonpos.mpr b)]
  linarith only [ep,left_comp t q g,rebate_min d i,rebate_min d (i+3)]
end Trail
end
end

section
noncomputable section
namespace Trail
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {d w e : Word} {a b c i j k x y z : ℕ}
theorem single (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d) (p : i+1<d.length) :
    2/3-6*Estimate.err+rebate d (i+1) ≤ gain d i (i+1) := by
  have ep : 0 ≤ Estimate.err := by norm_num [Estimate.err]
  unfold rebate
  rcases le_total (contact d (i+1)) (1/12) with l|l
  · rw [max_eq_left (sub_nonneg.mpr l)]
    linarith only [ep,fixed_pair ks t q p,l]
  rw [max_eq_right (sub_nonpos.mpr l),add_zero]
  exact gap_adj ks t q (Nat.lt_succ_self i) p
theorem pair (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d) (p : i+2<d.length) :
    3/2-15*Estimate.err + rebate d (i+1)+rebate d (i+2)-rebate d i-rebate d (i+3) ≤ gain d i (i+2) := by
  have ep : 0 ≤ Estimate.err := by norm_num [Estimate.err]
  cases h : down d (i+2) i with
  | true => exact comp t q h
  | false =>
    have g := Tri.triple_bound ks t q (Nat.lt_succ_self i) (Nat.lt_succ_self (i+1)) ⟨by omega,p,h⟩
    have a := gap_adj ks t q (Nat.lt_succ_self i) (by omega)
    have b := gap_adj ks t q (Nat.lt_succ_self (i+1)) p
    have f := fixed_pair ks t q (by omega : i+1<d.length)
    have z := fixed_pair ks t q p
    have k := Tri.link d i (i+1) (i+2)
    have x : 2*rebate d (i+1) ≤ gain d i (i+2)-3/2+15*Estimate.err := by
      unfold rebate
      rcases le_total (contact d (i+1)) (1/12) with l|l
      · rw [max_eq_left (sub_nonneg.mpr l)];linarith only [ep,k,b,f]
      rw [max_eq_right (sub_nonpos.mpr l)];linarith only [g]
    have y : 2*rebate d (i+2) ≤ gain d i (i+2)-3/2+15*Estimate.err := by
      unfold rebate
      rcases le_total (contact d (i+2)) (1/12) with l|l
      · rw [max_eq_left (sub_nonneg.mpr l)];linarith only [ep,k,a,z]
      rw [max_eq_right (sub_nonpos.mpr l)];linarith only [g]
    linarith only [x,y,rebate_nn d i,rebate_nn d (i+3)]
theorem path (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d) (k i : ℕ)
    (p : i+k < d.length) :
    3*(k:ℚ)/4+rebate d (i+1)-rebate d i-1/12-8*(k:ℚ)*Estimate.err ≤ gain d i (i+k) := by
  have ep : 0 ≤ Estimate.err := by norm_num [Estimate.err]
  match k with
  | 0 =>
    simp only [Nat.add_zero,Nat.cast_zero,Gaps.gain,sub_self]
    linarith only [rebate_le t (i+1),rebate_nn d i]
  | 1 =>
    rw [Nat.cast_one]
    linarith only [ep,single ks t q p,rebate_nn d i]
  | k+2 =>
    have z := path ks t q k (i+2) (by omega)
    rw [show i+2+k=i+(k+2) by omega] at z
    rw [Tri.link _ _ (i+2),Nat.cast_add,Nat.cast_ofNat]
    linarith only [ep,pair ks t q (by omega : i+2<d.length),z]
theorem whole (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d) (l : i < j)
    (p : j < d.length) :
    2*((j:ℚ)-i)/3-8*((j:ℚ)-i)*Estimate.err ≤ Estimate.h d j-Estimate.h d i ∧
    3*((j:ℚ)-i)/4-1/6-8*((j:ℚ)-i)*Estimate.err ≤ Estimate.h d j-Estimate.h d i := by
  constructor
  · have g := gap_many ks t q l.le p
    have ep : 0 ≤ Estimate.err := by norm_num [Estimate.err]
    have w : (i:ℚ) < j := by exact_mod_cast l
    unfold Gaps.gain at g
    linarith only [g,mul_nonneg (sub_nonneg.mpr w.le) ep]
  have z := path ks t q (j-i) i (by omega)
  rw [Nat.add_sub_of_le l.le,Nat.cast_sub l.le,Gaps.gain] at z
  linarith only [z,rebate_le t i,rebate_nn d (i+1)]
end Trail
end
end

section
noncomputable section
namespace Trail
open Finset Cover Insert Tercio Slots Balance Pivot Gaps Insert.Census
variable {d w e : Word} {a b c i j k x y z : ℕ}
theorem order (ks : KahnSaks) : Direction := by
  intro d t i j p h n v
  have g : 0 < Gaps.gain d i j := by
    cases l : down d j i with
    | true => exact lt_of_lt_of_le zero_lt_one (Estimate.stronger t l).1
    | false =>
      cases b : down d i j with
      | true =>
        have a : (orders d).countP (vote i j) = (orders d).length :=
          List.countP_eq_length.mpr (fun _ m => decide_eq_true (Rank.prior t b m))
        have f := Rank.mass_pos t
        unfold Rank.N at f
        omega
      | false =>
        have a : Estimate.rev d i j ≤ Estimate.q₀ := by
          rw [Estimate.rev,Estimate.q₀,div_le_div_iff₀ (Estimate.spos t)
            (by norm_num : (0:ℚ)<300000000),mul_comm,Estimate.size,Rank.V,Rank.N]
          exact_mod_cast v
        obtain ⟨_,m⟩ := make_model ks ⟨t,p,h,n,l,b⟩ a
        exact lt_of_lt_of_le (by norm_num [Estimate.err]) m.two_thirds
  have q := mul_pos g (show 0<N d from Estimate.spos t)
  rw [norm_gain t,sub_pos] at q
  change Rank.H d i < Rank.H d j
  exact_mod_cast q
def Shifted (d : Word) : Prop := ∀ i, i < d.length →
    -Estimate.Chord.D ≤ Estimate.h d i-((i:ℚ)+1) ∧ Estimate.h d i-((i:ℚ)+1) ≤ Estimate.Chord.D
def ShiftBound : Prop := ∀ d : Word, Topological d → Gap.Rare d → Shifted d
theorem upper_wait (t : Topological d) (p : i < d.length) :
    Estimate.wait d i + Estimate.h d i ≤ d.length+1 := by
  have u := total_le (orders d) (f:=fun w => (hi d i w : Int) + 1)
      (g:=fun _ => (d.length:Int)+1) (by
        intro w m
        have r := hi_len d i w
        have h := (mem_orders.mp m).1.length_eq
        rw [List.length_range] at h
        omega)
  have z := mean_identity t p
  rw [total_add,total_add] at z
  rw [total_const] at u
  change Rank.H d i + Rank.H d i = Rank.M d (d.getD i 0) + _ at z
  have a : Rank.W d i + Rank.H d i ≤ ((d.length:Int)+1)*Rank.N d := by
    unfold Rank.W Rank.N;omega
  rw [Estimate.wait_ratio,Estimate.h,← add_div,div_le_iff₀ (Estimate.spos t),Estimate.size]
  exact_mod_cast a
theorem wait_cap (ks : KahnSaks) (t : Topological d) (q : Gap.Rare d)
    (b : Shifted d) (p : i < d.length) : Estimate.wait d i ≤ 25 := by
  by_cases a : i=0
  · subst i
    have r := (b 0 p).2
    have v := Estimate.mark_min t (Nat.zero_le d.length) (d.getD 0 0)
    have l : 0 ≤ (Rank.wt 0 (d.getD 0 0):ℚ) := by positivity
    unfold Estimate.wait
    rw [Nat.cast_zero,Estimate.Chord.D] at r
    linarith only [v,l,r]
  by_cases h : i+1=d.length
  · have r := (b i p).1
    unfold Estimate.Chord.D at r
    have f := upper_wait t p
    rw [← h,Nat.cast_succ] at f
    linarith only [f,r]
  have z := (Loss.rails ks t q (by omega : i-1 < i) p).r453
  have k := (Loss.rails ks t q (Nat.lt_succ_self i) (by omega)).r453
  have r := (b (i-1) (by omega)).1
  have l := (b (i+1) (by omega)).2
  unfold Loss.σ Gaps.gain at z k
  unfold Estimate.Chord.D at r l
  rw [Nat.cast_sub (by omega),Nat.cast_one] at r
  rw [Nat.cast_succ] at l
  linarith only [z,k,r,l,le_max_right (Estimate.wait d (i-1)) (Estimate.wait d i),
    le_max_left (Estimate.wait d i) (Estimate.wait d (i+1))]
end Trail
end
end

section
noncomputable section
namespace Trail
open Finset Cover Insert Tercio Slots Balance Pivot Gaps
variable {d w e : Word} {a b c i j k x y z : ℕ}
theorem estimates (ks : KahnSaks) (b : ShiftBound) (x : Topological d)
    (y : Gap.Rare d) : Estimate.Local d := by
  refine ⟨b _ x y,first_bound x y,fun _ => wait_cap ks x y (b _ x y),
    fun _ _ => whole ks x y,fun _ _ => Loss.wait_both ks x y,
    fun _ _ g _ => Loss.wait_one ks x y g,?_⟩
  intro i j p
  rw [sub_right_comm]
  exact Gaps.slope ks x y p
theorem core (ks : KahnSaks) (b : ShiftBound) : Gaps.Core := by
  intro d t q _
  obtain ⟨x,y⟩ := raise_rare t q 100
  exact estimates ks b x y
open Insert.Census
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {p : List α} {W : List (List α)}
end Trail
end
end

section
namespace Resolution
open Balance Pivot Gaps Insert Tercio Cover
def distCount (W : List (List Nat)) (x y k : Nat) : Nat :=
  W.countP (fun w => decide (w.idxOf y = w.idxOf x+k))
def KS1984 : Prop :=
  ∀ (r : Nat → Nat → Prop) (labels : List Nat) (W : List (List Nat)),
    Strict r → Uniform r labels W →
    ∀ x ∈ labels, ∀ y ∈ labels, x ≠ y → ∀ k : Nat, 1 < k →
      distCount W x y (k-1) * distCount W x y (k+1) ≤ distCount W x y k ^ 2
theorem uniform {d : Word} (t : Topological d) :
    Uniform (edge d) (points d).toList (orders d) := by
  refine ⟨Finset.nodup_toList _,nodup_orders d,?_⟩
  intro w
  exact (Gaps.top t).symm.trans (strong (Gaps.strict t))
theorem fromKS (ks : KS1984) : Gaps.KahnSaks := by
  intro d t x y a b n j
  have g := ks _ _ _ (Gaps.strict t) (uniform t) x
    (Finset.mem_toList.mpr (mem_points.mpr a)) y (Finset.mem_toList.mpr (mem_points.mpr b))
    n (j+2) (by omega)
  rw [show j+2-1=j+1 by omega] at g
  simp only [rho,Rank.distance,Int.cast_natCast]
  change ((distCount (orders d) x y (j+1):Nat):ℚ) * (distCount (orders d) x y (j+2+1):ℚ)
    ≤ (distCount (orders d) x y (j+1+1):ℚ) ^ 2
  exact_mod_cast g
end Resolution
end
open Cover Insert Tercio
theorem sumMap (W : List (List ℕ)) (i : ℕ) :
    (W.map fun v => (v.idxOf i:ℤ)+1).sum = total W (fun v => pos v i) := by
  induction W with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,total,ih,pos]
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
open Cover Insert Tercio Balance
set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H1_R1.H3 := by
  intro arg bound d s p len crowned
  have k : Resolution.KS1984 := fun r p W s u =>
    arg r p W s.irrefl (@s.trans) u.points u.unique u.all
  have ks := Resolution.fromKS k
  have b : Trail.ShiftBound := by
    intro v top q j lt
    have f := bound v (orders v) ⟨top.earlier,top.transitive,nodup_orders v,
      (fun _ => mem_orders),q⟩ j lt
    dsimp only at f
    rw [sumMap] at f
    exact f
  obtain ⟨t,u,nd,all,rare⟩ := p
  have perm : s.Perm (orders d) :=
    Insert.same nd (nodup_orders d) fun w => (all w).trans mem_orders.symm
  have q : Gap.Rare d := by
    intro x y g h
    rw [← perm.countP_eq,← perm.length_eq]
    exact rare x y g h
  have top : Topological d := ⟨t,u⟩
  have localest := Trail.estimates ks b top q
  change Averages.inequalities d s
  apply (Averages.translate perm).mpr
  obtain ⟨e,eq⟩ := crowned
  subst d
  exact Estimate.assemble (d:=e) top localest (Gaps.delay ks top q localest) len
