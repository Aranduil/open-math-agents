import OMAStatements.S_identity_problem_sl3z

-- Reduction identity-problem-sl3z.R1 of Can some product of these 3x3 matrices be the identity?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_identity_problem_sl3z_R1

open OMA.S_identity_problem_sl3z

/-
The two certificate searches need to be sound on all valid lists. Their
completeness requirements are restricted to two kinds of semigroups.

Call a direction Y blocked if adjoining any one of the nontrivial shears
1 + tY creates an identity word. In H1 all changes of coordinates of the
elementary direction are blocked, and even the original shear lines are
missed. In H2 a nonzero shear is already available, a commuting direction
is blocked, and every return to their plane has strictly positive first
coordinate.

The certificate for an input can come from a finite enlargement. The key
point is escape below. If the first case fails, continue adding compatible
shears. The cycle of six elementary directions forces a blockage, since
otherwise a closed product or a Heisenberg calculation would produce 1.
We search for certificates on finite enlargements without having to test
either universal blocking condition.

The cyclic arrangement of the elementary matrices is inspired by D. Witte
Morris, Can Lattices in SL(n,R) Act on the Circle?, section 3, (3.7)
https://deductivepress.ca/dmorris/papers/CanLattAct.pdf
Here we use only positive products in a semigroup with no order assumed.
-/

def H1 : Prop := ∃ P : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × ℕ → Prop, PrimrecPred P ∧
    ∀ L, L ≠ [] → (∀ x ∈ L, (toMat x).det = 1) →
      let G := toMat '' {x | x ∈ L}
      let S := Subsemigroup.closure G
      (∀ n, P (L,n) → 1 ∉ S) ∧
      ((∀ φ : (Matrix (Fin 3) (Fin 3) ℤ) ≃ₐ[ℤ] (Matrix (Fin 3) (Fin 3) ℤ),
        let D := φ (Matrix.single 0 1 1)
        (∀ t : ℤ, 1 + t • D ∉ S) ∧
          (∀ t : ℤ, t ≠ 0 → 1 ∈ Subsemigroup.closure (insert (1 + t • D) G))) →
        ∃ n, P (L,n))

def H2 : Prop := ∃ P : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × ℕ → Prop, PrimrecPred P ∧
    ∀ L, L ≠ [] → (∀ x ∈ L, (toMat x).det = 1) →
      let G := toMat '' {x | x ∈ L}
      let S := Subsemigroup.closure G
      (∀ n, P (L,n) → 1 ∉ S) ∧
      ((∃ X Y : Matrix (Fin 3) (Fin 3) ℤ, X ≠ 0 ∧ Y ≠ 0 ∧
        X*X = 0 ∧ Y*Y = 0 ∧ X*Y = 0 ∧ Y*X = 0 ∧ 1 + X ∈ S ∧
        (∀ t : ℤ, t ≠ 0 → 1 ∈ Subsemigroup.closure (insert (1 + t • Y) G)) ∧
        (∀ r s : ℤ, 1 + r • X + s • Y ∈ S → 0 < r)) →
        ∃ n, P (L,n))

open Encodable

-- Integer arithmetic in the encoding used by Primcodable.
lemma iparts {α : Type} [Primcodable α] {f : α → ℤ} (hf : Primrec f) :
    Primrec (fun a => (f a).toNat) ∧ Primrec (fun a => (-(f a)).toNat) := by
  have hu := Primrec.encode.comp hf
  have hd := Primrec.nat_div.comp hu (Primrec.const 2)
  have he := Primrec.eq.comp (Primrec.nat_mod.comp hu (Primrec.const 2)) (Primrec.const 0)
  constructor
  · refine (Primrec.ite he hd (Primrec.const 0)).of_eq ?_
    intro a
    cases f a with
    | ofNat n => change (if (2*n)%2 = 0 then (2*n)/2 else 0) = n; split <;> omega
    | negSucc n => change (if (2*n+1)%2 = 0 then (2*n+1)/2 else 0) = _; split <;> omega
  · refine (Primrec.ite he (Primrec.const 0) (Primrec.nat_add.comp hd (Primrec.const 1))).of_eq ?_
    intro a
    cases f a with
    | ofNat n => change (if (2*n)%2 = 0 then 0 else (2*n)/2 + 1) = (-(n : ℤ)).toNat; split <;> omega
    | negSucc n => change (if (2*n+1)%2 = 0 then 0 else (2*n+1)/2 + 1) = _; split <;> omega

lemma idiff {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a : ℤ) - g a) := by
  apply Primrec.encode_iff.mp
  refine (Primrec.ite (Primrec.nat_le.comp hg hf)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hf hg))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hg hf))
      (Primrec.const 1))).of_eq ?_
  intro a
  cases hz : ((f a : ℤ) - g a) with
  | ofNat n => change _ = 2*n; change (f a : ℤ) - g a = ↑n at hz; split <;> omega
  | negSucc n => change _ = 2*n+1; split <;> omega

lemma iadd {α : Type} [Primcodable α] {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a + g a) := by
  refine (idiff (Primrec.nat_add.comp (iparts hf).1 (iparts hg).1)
    (Primrec.nat_add.comp (iparts hf).2 (iparts hg).2)).of_eq ?_
  intro a
  dsimp
  omega

lemma isub {α : Type} [Primcodable α] {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a - g a) := by
  refine (idiff (Primrec.nat_add.comp (iparts hf).1 (iparts hg).2)
    (Primrec.nat_add.comp (iparts hf).2 (iparts hg).1)).of_eq ?_
  intro a
  dsimp
  omega

lemma imul {α : Type} [Primcodable α] {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a * g a) := by
  obtain ⟨a,b⟩ := iparts hf
  obtain ⟨c,d⟩ := iparts hg
  refine (idiff (Primrec.nat_add.comp (Primrec.nat_mul.comp a c) (Primrec.nat_mul.comp b d))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp a d) (Primrec.nat_mul.comp b c))).of_eq ?_
  intro x
  dsimp
  have e (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  calc
    _ = ((↑(f x).toNat : ℤ) - (-(f x)).toNat) * ((↑(g x).toNat : ℤ) - (-(g x)).toNat) := by ring
    _ = _ := by rw [e, e]

lemma entryPR {α : Type} [Primcodable α] {f : α → (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)} (h : Primrec f)
    (i j : Fin 3) : Primrec (fun a => toMat (f a) i j) := by
  fin_cases i <;> fin_cases j
  · exact Primrec.fst.comp h
  · exact Primrec.fst.comp (Primrec.snd.comp h)
  · exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp h))
  · exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h)))
  · exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h))))
  · exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h)))))
  · exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h))))))
  · exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h)))))))
  · exact (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h))))))))

lemma determinantPR : Primrec (fun x => (toMat x).det) := by
  simp_rw [Matrix.det_fin_three]
  have p (i j : Fin 3) := entryPR (Primrec.id (α := (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ))) i j
  exact isub (iadd (iadd (isub (isub
    (imul (imul (p 0 0) (p 1 1)) (p 2 2)) (imul (imul (p 0 0) (p 1 2)) (p 2 1)))
    (imul (imul (p 0 1) (p 1 0)) (p 2 2))) (imul (imul (p 0 1) (p 1 2)) (p 2 0)))
    (imul (imul (p 0 2) (p 1 0)) (p 2 1))) (imul (imul (p 0 2) (p 1 1)) (p 2 0))

lemma tuplePR {α : Type} [Primcodable α] {f : α → Matrix (Fin 3) (Fin 3) ℤ}
    (h : ∀ i j, Primrec fun a => f a i j) :
    Primrec (fun a => (f a 0 0, f a 0 1, f a 0 2, f a 1 0, f a 1 1, f a 1 2, f a 2 0, f a 2 1, f a 2 2)) := by
  repeat' first | apply Primrec.pair | exact h _ _

lemma tupleSpec (m : Matrix (Fin 3) (Fin 3) ℤ) :
    toMat (m 0 0, m 0 1, m 0 2, m 1 0, m 1 1, m 1 2, m 2 0, m 2 1, m 2 2) = m := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 800000 in
lemma productPR : ∃ f : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ),
    Primrec f ∧ ∀ w, toMat (f w) = (w.map toMat).prod := by
  let c : Matrix (Fin 3) (Fin 3) ℤ → (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun m =>
    (m 0 0, m 0 1, m 0 2, m 1 0, m 1 1, m 1 2, m 2 0, m 2 1, m 2 2)
  have hc : ∀ m, toMat (c m) = m := tupleSpec
  let step := fun x y => c (toMat x * toMat y)
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    refine tuplePR (f := fun p : (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) => toMat p.1 * toMat p.2) ?_
    intro i j
    simp_rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact iadd (iadd (imul (entryPR Primrec.fst i 0) (entryPR Primrec.snd 0 j))
      (imul (entryPR Primrec.fst i 1) (entryPR Primrec.snd 1 j)))
      (imul (entryPR Primrec.fst i 2) (entryPR Primrec.snd 2 j))
  refine ⟨List.foldr step (c 1), ?_, ?_⟩
  · refine Primrec.list_foldr (h := fun _ p => step p.1 p.2)
      Primrec.id (Primrec.const (c 1)) (Primrec₂.mk ?_)
    exact hs.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  · intro w
    induction w with
    | nil => simpa using hc 1
    | cons x w ih => simp only [List.foldr_cons, step, hc, ih, List.map_cons, List.prod_cons]

lemma forallListPR {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β}
    {p : α → β → Prop} (hf : Primrec f)
    (hp : PrimrecPred fun y : α × β => p y.1 y.2) :
    PrimrecPred fun x => ∀ b ∈ f x, p x b := by
  classical
  let step (x : α) (b : β) (q : Bool) := if p x b then q else false
  have h : Primrec (fun x => (f x).foldr (step x) true) := by
    refine Primrec.list_foldr (h := fun x y => step x y.1 y.2)
      hf (Primrec.const true) (Primrec₂.mk ?_)
    exact Primrec.ite (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd) (Primrec.const false)
  refine (Primrec.eq.comp h (Primrec.const true)).of_eq ?_
  intro x
  induction f x with
  | nil => simp
  | cons b l ih => by_cases e : p x b <;> simp [step, e] at ih ⊢; exact ih

lemma existsRE {α β : Type} [Primcodable α] [Denumerable β]
    {p : α → β → Prop} (hp : PrimrecPred (fun x : α × β => p x.1 x.2)) :
    REPred fun a => ∃ w, p a w := by
  classical
  let g (a : α) (n : ℕ) : Option Unit :=
    if p a (Denumerable.ofNat β n) then some () else none
  have hg : Primrec₂ g := by
    apply Primrec₂.mk
    exact Primrec.ite (hp.comp (Primrec.fst.pair ((Primrec.ofNat β).comp Primrec.snd)))
      (Primrec.const (some ())) (Primrec.const none)
  refine (Partrec.rfindOpt hg.to_comp).dom_re.of_eq ?_
  intro a
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, u, hu⟩
    refine ⟨Denumerable.ofNat β n, ?_⟩
    by_contra h
    simp [g, h] at hu
  · rintro ⟨w, hw⟩
    exact ⟨encode w, (), by simp [g, Denumerable.ofNat_encode, hw]⟩

lemma wordLift {α : Type} (L w : List α) (h : ∀ x ∈ w, x ∈ L) :
    ∃ u : List (Fin L.length), u.map (fun i => L[i]) = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x w ih =>
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (h x (by simp))
    obtain ⟨u, hu⟩ := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    exact ⟨i :: u, by rw [List.map_cons, hu]; exact congrArg (fun a => a :: w) hi⟩

lemma wordIff (L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (P : Matrix (Fin 3) (Fin 3) ℤ → Prop) :
    (∃ w : List (Fin L.length), w ≠ [] ∧ P (w.map fun k => toMat L[k]).prod) ↔
    ∃ w : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ), w ≠ [] ∧ (∀ x ∈ w, x ∈ L) ∧ P (w.map toMat).prod := by
  constructor
  · rintro ⟨w,hw,hp⟩
    refine ⟨w.map (fun i => L[i]), by simpa, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact List.getElem_mem _
    · simpa only [List.map_map, Function.comp_def] using hp
  · rintro ⟨w,hw,hl,hp⟩
    obtain ⟨u,rfl⟩ := wordLift L w hl
    exact ⟨u, by simpa using hw, by simpa only [List.map_map, Function.comp_def] using hp⟩

lemma memPR {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {g : α → β}
    (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun x => g x ∈ f x := by
  have e := forallListPR (p := fun x b => b ≠ g x) hf
    (Primrec.eq.comp Primrec.snd (hg.comp Primrec.fst)).not
  exact e.not.of_eq (by intro x; simp)

lemma validPR : PrimrecPred (fun L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) =>
    L ≠ [] ∧ (∀ x ∈ L, (toMat x).det = 1)) :=
  ((Primrec.eq.comp Primrec.id (Primrec.const [])).not).and
    (forallListPR (p := fun _ x => (toMat x).det = 1) Primrec.id
      (Primrec.eq.comp (determinantPR.comp Primrec.snd) (Primrec.const 1)))

-- A tuple word is a finite witness. An index lifts each of its letters.
lemma idRE : REPred IdentityProblem := by
  obtain ⟨f,hf,spec⟩ := productPR
  let e : (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := (1,0,0,0,1,0,0,0,1)
  have he (x : (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) : x = e ↔ toMat x = 1 := by
    have e1 : toMat e = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    constructor
    · rintro rfl; exact e1
    · intro h
      let c : Matrix (Fin 3) (Fin 3) ℤ → (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun m =>
        (m 0 0, m 0 1, m 0 2, m 1 0, m 1 1, m 1 2, m 2 0, m 2 1, m 2 2)
      exact congrArg c (h.trans e1.symm)
  have pr : PrimrecPred fun y : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) =>
      (y.1 ≠ [] ∧ ∀ x ∈ y.1, (toMat x).det = 1) ∧
       y.2 ≠ [] ∧ (∀ x ∈ y.2, x ∈ y.1) ∧ f y.2 = e := by
    refine (validPR.comp Primrec.fst).and
      (((Primrec.eq.comp Primrec.snd (Primrec.const [])).not).and
        (PrimrecPred.and ?_ (Primrec.eq.comp (hf.comp Primrec.snd) (Primrec.const e))))
    refine forallListPR (p := fun y : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) => fun x => x ∈ y.1) Primrec.snd ?_
    exact memPR (Primrec.fst.comp Primrec.fst) Primrec.snd
  refine (existsRE (p := fun L w =>
    (L ≠ [] ∧ ∀ x ∈ L, (toMat x).det = 1) ∧
    w ≠ [] ∧ (∀ x ∈ w, x ∈ L) ∧ f w = e) pr).of_eq ?_
  intro L
  unfold IdentityProblem
  rw [wordIff L (fun m => m = 1)]
  simp only [he, spec, ← exists_and_left, and_assoc]

-- The projection of a unitriangular return is (x,y). Repeating blocks
-- with opposite projections multiplies their central error by n.
lemma pumpPair (R : ℤ → ℤ → ℤ → Prop)
    (mul : ∀ {x y z a b c}, R x y z → R a b c → R (x+a) (y+b) (z+c+x*b))
    {x y z z' : ℤ} (a : R x y z) (b : R (-x) (-y) z')
    (n : ℕ) (hn : 0 < n) :
    ∃ u v, R (n*x) (n*y) u ∧ R (-(n*x)) (-(n*y)) v ∧
      u+v-(n*x)*(n*y) = (n : ℤ)*(z+z'-x*y) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      exact ⟨z,z',by simpa using a, by simpa using b, by simp⟩
    obtain ⟨u,v,hu,hv,he⟩ := ih (by omega)
    refine ⟨u+z+n*x*y, v+z'+(-(n*x))*(-y), ?_, ?_, ?_⟩
    · simpa only [Nat.cast_succ, add_mul, one_mul] using mul hu a
    · simpa only [Nat.cast_succ, add_mul, one_mul, neg_add] using mul hv b
    · push_cast
      linear_combination he

-- Changing the order of the four blocks gives opposite quadratic terms.
lemma centralBoth (R : ℤ → ℤ → ℤ → Prop)
    (mul : ∀ {x y z a b c}, R x y z → R a b c → R (x+a) (y+b) (z+c+x*b))
    {x y z z' a b c c' : ℤ}
    (hx : R x y z) (hx' : R (-x) (-y) z')
    (ha : R a b c) (ha' : R (-a) (-b) c')
    (n : ℕ) (hn : 0 < n) :
    let k := z+z'-x*y+(c+c'-a*b)
    let d := x*b-a*y
    R 0 0 (n*(k+n*d)) ∧ R 0 0 (n*(k-n*d)) := by
  obtain ⟨u,v,hu,hv,he⟩ := pumpPair R mul hx hx' n hn
  obtain ⟨p,q,hp,hq,hf⟩ := pumpPair R mul ha ha' n hn
  constructor
  · convert mul (mul (mul hu hp) hv) hq using 1 <;> first | ring1 | linear_combination -he - hf
  · convert mul (mul (mul hp hu) hq) hv using 1 <;> first | ring1 | linear_combination -he - hf

lemma centralTimes (R : ℤ → ℤ → ℤ → Prop)
    (mul : ∀ {x y z a b c}, R x y z → R a b c → R (x+a) (y+b) (z+c+x*b))
    {z : ℤ} (hz : R 0 0 z) {n : ℕ} (hn : 0 < n) : R 0 0 (n*z) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simpa using hz
    simpa only [zero_add, zero_mul, add_zero, Nat.cast_succ, add_mul, one_mul]
      using mul (ih (by omega)) hz

lemma centralCancel (R : ℤ → ℤ → ℤ → Prop)
    (mul : ∀ {x y z a b c}, R x y z → R a b c → R (x+a) (y+b) (z+c+x*b))
    {z w : ℤ} (hz : R 0 0 z) (hw : R 0 0 w) (pz : 0 < z) (nw : w < 0) :
    R 0 0 0 := by
  have h := mul (centralTimes R mul hz (n := (-w).toNat) (by omega))
    (centralTimes R mul hw (n := z.toNat) (by omega))
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -w), Int.toNat_of_nonneg pz.le] at h
  convert h using 1 <;> ring

lemma forceZero (R : ℤ → ℤ → ℤ → Prop)
    (mul : ∀ {x y z a b c}, R x y z → R a b c → R (x+a) (y+b) (z+c+x*b))
    {x y z z' a b c c' : ℤ}
    (hx : R x y z) (hx' : R (-x) (-y) z')
    (ha : R a b c) (ha' : R (-a) (-b) c')
    (hd : x*b-a*y ≠ 0) : R 0 0 0 := by
  let k := z+z'-x*y+(c+c'-a*b)
  let d := x*b-a*y
  let n := k.natAbs + 1
  have h : 0 < n := Nat.succ_pos _
  have nh : (0:ℤ) < n := by omega
  have hk : -(n : ℤ) < k ∧ k < n := by dsimp [n]; omega
  obtain ⟨hp, hm⟩ := centralBoth R mul hx hx' ha ha' n h
  change R 0 0 (n*(k+n*d)) at hp
  change R 0 0 (n*(k-n*d)) at hm
  change d ≠ 0 at hd
  rcases lt_or_gt_of_ne hd with he | he
  · have e := mul_le_mul_of_nonneg_left (by omega : d ≤ -1) nh.le
    exact centralCancel R mul hm hp (mul_pos nh (by linarith)) (mul_neg_of_pos_of_neg nh (by linarith))
  · have e := mul_le_mul_of_nonneg_left (by omega : 1 ≤ d) nh.le
    exact centralCancel R mul hp hm (mul_pos nh (by linarith)) (mul_neg_of_pos_of_neg nh (by linarith))

lemma uprod {S : Matrix (Fin 3) (Fin 3) ℤ → Prop}
    (hs : ∀ {a b}, S a → S b → S (a*b)) :
    ∀ {x y z a b c : ℤ}, S !![1,x,z;0,1,y;0,0,1] → S !![1,a,c;0,1,b;0,0,1] →
      S !![1,x+a,z+c+x*b;0,1,y+b;0,0,1] := by
  intro x y z a b c h₁ h₂
  convert hs h₁ h₂ using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma corner {S : Matrix (Fin 3) (Fin 3) ℤ → Prop}
    (hs : ∀ {a b}, S a → S b → S (a*b)) {x y z t : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hx₁ : S !![1,x,0;0,1,0;0,0,1]) (hx₂ : S !![1,-x,z;0,1,0;0,0,1])
    (hy₁ : S !![1,0,0;0,1,y;0,0,1]) (hy₂ : S !![1,0,t;0,1,-y;0,0,1]) : S 1 := by
  have hh := forceZero (fun a b c => S !![1,a,c;0,1,b;0,0,1]) (uprod hs)
    (x := x) (y := 0) (z := 0) (z' := z) (a := 0) (b := y) (c := 0) (c' := t)
    hx₁ (by simpa only [neg_zero] using hx₂) hy₁ (by simpa only [neg_zero] using hy₂)
    (by simpa using mul_ne_zero hx hy)
  convert hh using 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 1200000 in
lemma rootCorner {S : Matrix (Fin 3) (Fin 3) ℤ → Prop}
    (hs : ∀ {a b}, S a → S b → S (a*b))
    (e : Equiv.Perm (Fin 3)) {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx₁ : S (1 + Matrix.single (e 0) (e 1) x)) (hy₁ : S (1 + Matrix.single (e 1) (e 2) y))
    (hx₂ : S (1 + (Matrix.single (e 0) (e 2) z - Matrix.single (e 0) (e 1) x)))
    (hy₂ : S (1 + (Matrix.single (e 0) (e 2) z - Matrix.single (e 1) (e 2) y))) : S 1 := by
  let T := Matrix.reindexAlgEquiv ℤ ℤ e
  have ht : ∀ {a b}, S (T a) → S (T b) → S (T (a*b)) := by
    intro a b ha hb
    rw [map_mul]
    exact hs ha hb
  rw [← map_one T]
  apply corner (S := fun m => S (T m)) ht (z := z) (t := z) hx hy
  case' hx₁ => convert hx₁ using 1
  case' hx₂ => convert hx₂ using 1
  case' hy₁ => convert hy₁ using 1
  case' hy₂ => convert hy₂ using 1
  all_goals
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [T, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.single_apply, EmbeddingLike.apply_eq_iff_eq]
    fin_cases i <;> fin_cases j <;> simp

lemma telescope {S : Matrix (Fin 3) (Fin 3) ℤ → Prop}
    (hs : ∀ {a b}, S a → S b → S (a*b))
    {A B C D E F : Matrix (Fin 3) (Fin 3) ℤ}
    (aa : A * A = 0)
    (ab : A * B = 0) (bb : B * B = 0) (bc : B * C = 0) (cc : C * C = 0)
    (cd : C * D = 0) (dd : D * D = 0) (de : D * E = 0) (ee : E * E = 0)
    (ef : E * F = 0) (ff : F * F = 0) (fa : F * A = 0)
    (p : S (1+(B-A))) (q : S (1+(C-B))) (r : S (1+(D-C)))
    (s : S (1+(E-D))) (t : S (1+(F-E))) (u : S (1+(A-F))) : S 1 := by
  have step (X Y : Matrix (Fin 3) (Fin 3) ℤ) (h : X*X = 0) (i : X*Y = 0) :
      (1+X)*(1+(Y-X)) = 1+Y := by
    rw [add_mul, one_mul, mul_add, mul_one, mul_sub, h, i]
    abel
  have h := hs (hs (hs (hs (hs p q) r) s) t) u
  have v : (1+A)*(((((1+(B-A))*(1+(C-B)))*(1+(D-C)))*(1+(E-D)))*(1+(F-E))*(1+(A-F))) =
      1+A := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      step _ _ aa ab, step _ _ bb bc, step _ _ cc cd, step _ _ dd de, step _ _ ee ef,
      step _ _ ff fa]
  have hA : (1-A)*(1+A) = 1 := by rw [sub_mul, one_mul, mul_add, mul_one, aa]; abel
  have v' := congrArg (fun m => (1-A)*m) v
  rw [← mul_assoc, hA, one_mul] at v'
  rwa [v'] at h

-- Every orientation of the hexagon has a sink or is a directed cycle.
lemma orient {a b c d e f u v w x y z P : Prop}
    (ha : a ∨ u) (hb : b ∨ v) (hc : c ∨ w) (hd : d ∨ x) (he : e ∨ y) (hf : f ∨ z)
    (ab : a → v → P) (bc : b → w → P) (cd : c → x → P)
    (de : d → y → P) (ef : e → z → P) (fa : f → u → P)
    (plus : a → b → c → d → e → f → P) (minus : z → y → x → w → v → u → P) : P := by
  by_contra hn
  rcases ha with ca | ca
  · have cb := hb.resolve_right (fun h => hn (ab ca h))
    have cc := hc.resolve_right (fun h => hn (bc cb h))
    have dd := hd.resolve_right (fun h => hn (cd cc h))
    have ee := he.resolve_right (fun h => hn (de dd h))
    have ff := hf.resolve_right (fun h => hn (ef ee h))
    exact hn (plus ca cb cc dd ee ff)
  · have ff := hf.resolve_left (fun h => hn (fa h ca))
    have ee := he.resolve_left (fun h => hn (ef h ff))
    have dd := hd.resolve_left (fun h => hn (de h ee))
    have cc := hc.resolve_left (fun h => hn (cd h dd))
    have bb := hb.resolve_left (fun h => hn (bc h cc))
    exact hn (minus ff ee dd cc bb ca)

open Matrix in
set_option maxHeartbeats 1200000 in
lemma hexagon {S : Matrix (Fin 3) (Fin 3) ℤ → Prop}
    (hs : ∀ {a b}, S a → S b → S (a*b))
    {a b c d e f : ℤ}
    (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0) (ne : e ≠ 0) (nf : f ≠ 0)
    (ha : S (1 + single 0 1 a)) (hb : S (1 + single 0 2 b))
    (hc : S (1 + single 1 2 c)) (hd : S (1 + single 1 0 d))
    (he : S (1 + single 2 0 e)) (hf : S (1 + single 2 1 f))
    (hab : S (1+(single 0 2 b - single 0 1 a)) ∨ S (1+(single 0 1 a - single 0 2 b)))
    (hbc : S (1+(single 1 2 c - single 0 2 b)) ∨ S (1+(single 0 2 b - single 1 2 c)))
    (hcd : S (1+(single 1 0 d - single 1 2 c)) ∨ S (1+(single 1 2 c - single 1 0 d)))
    (hde : S (1+(single 2 0 e - single 1 0 d)) ∨ S (1+(single 1 0 d - single 2 0 e)))
    (hef : S (1+(single 2 1 f - single 2 0 e)) ∨ S (1+(single 2 0 e - single 2 1 f)))
    (hfa : S (1+(single 0 1 a - single 2 1 f)) ∨ S (1+(single 2 1 f - single 0 1 a))) :
    S 1 := by
  refine orient hab hbc hcd hde hef hfa ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun h k => rootCorner hs (Equiv.refl _) na nc ha hc h k
  · exact fun h k => rootCorner hs (Equiv.swap 0 1) nd nb hd hb k h
  · exact fun h k => rootCorner hs ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) nc ne hc he h k
  · exact fun h k => rootCorner hs (Equiv.swap 0 2) nf nd hf hd k h
  · exact fun h k => rootCorner hs ((Equiv.swap 0 1).trans (Equiv.swap 1 2)) ne na he ha h k
  · exact fun h k => rootCorner hs (Equiv.swap 1 2) nb nf hb hf k h
  · intro i j k l m n
    refine telescope hs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j k l m n
    all_goals exact single_mul_single_of_ne _ _ _ _ (by decide) _
  · intro i j k l m n
    refine telescope hs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j k l m n
    all_goals exact single_mul_single_of_ne _ _ _ _ (by decide) _

lemma stepMul {M : Type} [Ring M] (S : Subsemigroup M) {X : M} (hX : X*X=0)
    {k : ℤ} (hk : 1 + k • X ∈ S) {n : ℤ} (hn : 0 < n) :
    1 + (n*k) • X ∈ S := by
  lift n to ℕ using hn.le
  induction n with
  | zero => simp at hn
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simpa using hk
    have m := S.mul_mem (ih (by omega)) hk
    convert m using 1
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm,
      hX, smul_zero, smul_zero, Nat.cast_succ, add_mul, one_mul, add_smul]
    abel

-- A negative first coordinate can be cancelled using copies of 1 + X.
lemma strictCut {M : Type} [Ring M] (S : Subsemigroup M) {X Y : M}
    (xx : X*X = 0) (yx : Y*X = 0)
    (p : 1 + X ∈ S) (miss : ∀ n : ℤ, 1 + n • Y ∉ S) :
    ∀ r s : ℤ, 1 + r • X + s • Y ∈ S → 0 < r := by
  intro r s hrs
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have h := S.mul_mem hrs (stepMul S xx (k := 1) (by simpa using p) (n := -r) (by omega))
    apply False.elim
    apply miss s
    convert h using 1
    rw [mul_one, neg_smul, mul_add, mul_one, mul_neg, mul_smul_comm, add_mul, add_mul,
      one_mul, smul_mul_assoc, smul_mul_assoc, xx, yx, smul_zero, smul_zero, add_zero, add_zero]
    abel
  · subst r
    exact False.elim (miss s (by simpa using hrs))
  · exact hr

lemma shearDet {X : Matrix (Fin 3) (Fin 3) ℤ} (h : X*X=0) : (1+X).det = 1 := by
  have hi : (1+X) * (1-X) = 1 := by
    rw [mul_sub,mul_one,add_mul,one_mul,h]; abel
  have hi' := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_one] at hi'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hi' with e | e
  · exact e
  let f := Int.castRingHom ℝ
  let B := f.mapMatrix X
  have hb : B * B = 0 := by unfold B; rw [← map_mul, h, map_zero]
  have hc : (1 + (1/2:ℝ) • B) * (1 + (1/2:ℝ) • B) = 1+B := by
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, hb,
      smul_zero, smul_zero, add_zero, add_assoc, ← add_smul]
    norm_num
  have hd := congrArg Matrix.det hc
  rw [Matrix.det_mul] at hd
  have hn : 0 ≤ (1+B).det := hd ▸ mul_self_nonneg _
  have hm := f.map_det (1+X)
  rw [e, map_add, map_one, map_neg, map_one] at hm
  change (-1:ℝ) = (1+B).det at hm
  linarith

lemma squareScale {M : Type} [Ring M] {X : M} (hx : X*X=0) (r : ℤ) :
    (r • X)*(r • X)=0 := by
  rw [smul_mul_assoc, mul_smul_comm, hx, smul_zero, smul_zero]

-- Choose a common positive multiple while retaining each direction sign.
lemma aligned {M : Type} [Ring M] (S : Subsemigroup M) (D : Finset M)
    (h : ∀ X ∈ D, X*X=0 ∧ ∃ t : ℤ, t ≠ 0 ∧ 1 + t • X ∈ S) :
    ∃ n : ℤ, 0 < n ∧ ∀ X ∈ D, 1 + n • X ∈ S ∨ 1 + n • (-X) ∈ S := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert X D _ ih =>
    obtain ⟨xx,t,nt,ht⟩ := h X (Finset.mem_insert_self _ _)
    have hD := fun Y (hy : Y ∈ D) => h Y (Finset.mem_insert_of_mem hy)
    obtain ⟨n,hn,hh⟩ := ih hD
    refine ⟨n*|t|, mul_pos hn (abs_pos.mpr nt), ?_⟩
    intro Y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rcases lt_or_gt_of_ne nt with neg | pos
      · right
        rw [abs_of_neg neg, mul_neg, neg_smul, smul_neg, neg_neg]
        exact stepMul S xx ht hn
      · left
        rw [abs_of_pos pos]
        exact stepMul S xx ht hn
    · rw [mul_comm]
      rcases hh Y hy with hY | hY
      · exact Or.inl (stepMul S (hD Y hy).1 hY (abs_pos.mpr nt))
      · exact Or.inr (stepMul S (by rw [neg_mul, mul_neg, neg_neg, (hD Y hy).1]) hY
          (abs_pos.mpr nt))

lemma splitSigns {M : Type} [Ring M] (S : Subsemigroup M) {X Y : M} {n : ℤ}
    (h : 1 + n • (X-Y) ∈ S ∨ 1 + n • (-(X-Y)) ∈ S) :
    1 + (n • X - n • Y) ∈ S ∨ 1 + (n • Y - n • X) ∈ S := by
  rw [neg_sub, smul_sub, smul_sub] at h
  exact h

open Matrix in
set_option maxHeartbeats 1200000 in
lemma scaledHex (S : Subsemigroup (Matrix (Fin 3) (Fin 3) ℤ))
    {a b c d e f : ℤ}
    (na : a ≠ 0) (ha : 1 + single 0 1 a ∈ S)
    (nb : b ≠ 0) (hb : 1 + single 0 2 b ∈ S)
    (nc : c ≠ 0) (hc : 1 + single 1 2 c ∈ S)
    (nd : d ≠ 0) (hd : 1 + single 1 0 d ∈ S)
    (ne : e ≠ 0) (he : 1 + single 2 0 e ∈ S)
    (nf : f ≠ 0) (hf : 1 + single 2 1 f ∈ S)
    (hab : ∃ t : ℤ, t ≠ 0 ∧ 1 + t • (single 0 2 b - single 0 1 a) ∈ S)
    (hbc : ∃ t : ℤ, t ≠ 0 ∧ 1 + t • (single 1 2 c - single 0 2 b) ∈ S)
    (hcd : ∃ t : ℤ, t ≠ 0 ∧ 1 + t • (single 1 0 d - single 1 2 c) ∈ S)
    (hde : ∃ t : ℤ, t ≠ 0 ∧ 1 + t • (single 2 0 e - single 1 0 d) ∈ S)
    (hef : ∃ t : ℤ, t ≠ 0 ∧ 1 + t • (single 2 1 f - single 2 0 e) ∈ S)
    (hfa : ∃ t : ℤ, t ≠ 0 ∧ 1 + t • (single 0 1 a - single 2 1 f) ∈ S) :
    1 ∈ S := by
  let D : Finset (Matrix (Fin 3) (Fin 3) ℤ) := {
    single 0 2 b - single 0 1 a,
    single 1 2 c - single 0 2 b,
    single 1 0 d - single 1 2 c,
    single 2 0 e - single 1 0 d,
    single 2 1 f - single 2 0 e,
    single 0 1 a - single 2 1 f}
  have hD : ∀ X ∈ D, X*X=0 ∧ ∃ t : ℤ, t ≠ 0 ∧ 1 + t • X ∈ S := by
    intro X hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨?_, by assumption⟩
      rw [sub_mul, mul_sub, mul_sub]
      simp only [single_mul_single_of_ne _ _ _ _ (by decide : (0 : Fin 3) ≠ 1) _,
        single_mul_single_of_ne _ _ _ _ (by decide : (0 : Fin 3) ≠ 2) _,
        single_mul_single_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 0) _,
        single_mul_single_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2) _,
        single_mul_single_of_ne _ _ _ _ (by decide : (2 : Fin 3) ≠ 0) _,
        single_mul_single_of_ne _ _ _ _ (by decide : (2 : Fin 3) ≠ 1) _, sub_zero]
  obtain ⟨n, hn, hu⟩ := aligned S D hD
  have zn (t : ℤ) : n • t = n * t := by rw [zsmul_eq_mul, Int.cast_id]
  refine hexagon (S := fun m => m ∈ S) (fun h k => S.mul_mem h k)
    (mul_ne_zero hn.ne' na)
    (mul_ne_zero hn.ne' nb)
    (mul_ne_zero hn.ne' nc)
    (mul_ne_zero hn.ne' nd)
    (mul_ne_zero hn.ne' ne)
    (mul_ne_zero hn.ne' nf)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [mul_one, smul_single, zn] using
      stepMul S (X := single 0 1 a) (single_mul_single_of_ne _ _ _ _ (by decide) _)
        (k := 1) (by simpa using ha) hn
  · simpa only [mul_one, smul_single, zn] using
      stepMul S (X := single 0 2 b) (single_mul_single_of_ne _ _ _ _ (by decide) _)
        (k := 1) (by simpa using hb) hn
  · simpa only [mul_one, smul_single, zn] using
      stepMul S (X := single 1 2 c) (single_mul_single_of_ne _ _ _ _ (by decide) _)
        (k := 1) (by simpa using hc) hn
  · simpa only [mul_one, smul_single, zn] using
      stepMul S (X := single 1 0 d) (single_mul_single_of_ne _ _ _ _ (by decide) _)
        (k := 1) (by simpa using hd) hn
  · simpa only [mul_one, smul_single, zn] using
      stepMul S (X := single 2 0 e) (single_mul_single_of_ne _ _ _ _ (by decide) _)
        (k := 1) (by simpa using he) hn
  · simpa only [mul_one, smul_single, zn] using
      stepMul S (X := single 2 1 f) (single_mul_single_of_ne _ _ _ _ (by decide) _)
        (k := 1) (by simpa using hf) hn
  · simpa only [smul_single, zn] using
      splitSigns S (X := single 0 2 b) (Y := single 0 1 a) (hu _ (by simp [D]))
  · simpa only [smul_single, zn] using
      splitSigns S (X := single 1 2 c) (Y := single 0 2 b) (hu _ (by simp [D]))
  · simpa only [smul_single, zn] using
      splitSigns S (X := single 1 0 d) (Y := single 1 2 c) (hu _ (by simp [D]))
  · simpa only [smul_single, zn] using
      splitSigns S (X := single 2 0 e) (Y := single 1 0 d) (hu _ (by simp [D]))
  · simpa only [smul_single, zn] using
      splitSigns S (X := single 2 1 f) (Y := single 2 0 e) (hu _ (by simp [D]))
  · simpa only [smul_single, zn] using
      splitSigns S (X := single 0 1 a) (Y := single 2 1 f) (hu _ (by simp [D]))

open Matrix in
lemma continueAxis (C : Subsemigroup (Matrix (Fin 3) (Fin 3) ℤ) → Prop)
    (grow : ∀ {S}, C S → ∀ {X Y : Matrix (Fin 3) (Fin 3) ℤ},
      1 + X ∈ S → X*X = 0 → Y*Y = 0 → X*Y = 0 → Y*X = 0 → Y ≠ 0 →
      ∃ T, C T ∧ S ≤ T ∧ ∃ t : ℤ, t ≠ 0 ∧ 1 + t • Y ∈ T)
    {S} (h : C S) {i j k l : Fin 3} {a : ℤ}
    (ha : 1 + single i j a ∈ S) (ij : j ≠ i) (lk : l ≠ k)
    (jk : j ≠ k) (li : l ≠ i) :
    ∃ T, C T ∧ S ≤ T ∧ ∃ b : ℤ, b ≠ 0 ∧ 1 + single k l b ∈ T := by
  have h1 : (single k l (1 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ) ≠ 0 := by
    intro he
    have hx := congrArg (fun m : Matrix (Fin 3) (Fin 3) ℤ => m k l) he
    simp at hx
  obtain ⟨T,ht,le,b,hb,hs⟩ := grow h ha
    (single_mul_single_of_ne _ _ _ _ ij _) (single_mul_single_of_ne _ _ _ _ lk _)
    (single_mul_single_of_ne _ _ _ _ jk _) (single_mul_single_of_ne _ _ _ _ li _) h1
  exact ⟨T,ht,le,b,hb,by simpa only [smul_single, zsmul_eq_mul, Int.cast_id, mul_one] using hs⟩

open Matrix in
lemma continueEdge (C : Subsemigroup (Matrix (Fin 3) (Fin 3) ℤ) → Prop)
    (grow : ∀ {S}, C S → ∀ {X Y : Matrix (Fin 3) (Fin 3) ℤ},
      1 + X ∈ S → X*X = 0 → Y*Y = 0 → X*Y = 0 → Y*X = 0 → Y ≠ 0 →
      ∃ T, C T ∧ S ≤ T ∧ ∃ t : ℤ, t ≠ 0 ∧ 1 + t • Y ∈ T)
    {S} (h : C S) {i j k l : Fin 3} {a b : ℤ}
    (ha : 1 + single i j a ∈ S) (na : a ≠ 0)
    (ij : j ≠ i) (lk : l ≠ k) (jk : j ≠ k) (li : l ≠ i) (neq : ¬(k=i ∧ l=j)) :
    ∃ T, C T ∧ S ≤ T ∧ ∃ t : ℤ, t ≠ 0 ∧ 1 + t • (single k l b - single i j a) ∈ T := by
  refine grow h ha (single_mul_single_of_ne _ _ _ _ ij _) ?_ ?_ ?_ ?_
  · simp only [sub_mul, mul_sub, single_mul_single_of_ne _ _ _ _ ij _,
      single_mul_single_of_ne _ _ _ _ lk _, single_mul_single_of_ne _ _ _ _ jk _,
      single_mul_single_of_ne _ _ _ _ li _, sub_zero]
  · rw [mul_sub, single_mul_single_of_ne _ _ _ _ jk _, single_mul_single_of_ne _ _ _ _ ij _, sub_zero]
  · rw [sub_mul, single_mul_single_of_ne _ _ _ _ li _, single_mul_single_of_ne _ _ _ _ ij _, sub_zero]
  · intro he
    have hx := congrArg (fun m : Matrix (Fin 3) (Fin 3) ℤ => m i j) he
    simp [neq, na] at hx

open Matrix in
set_option maxHeartbeats 1400000 in
lemma saturate (C : Subsemigroup (Matrix (Fin 3) (Fin 3) ℤ) → Prop)
    (grow : ∀ {S}, C S → ∀ {X Y : Matrix (Fin 3) (Fin 3) ℤ},
      1 + X ∈ S → X*X = 0 → Y*Y = 0 → X*Y = 0 → Y*X = 0 → Y ≠ 0 →
      ∃ T, C T ∧ S ≤ T ∧ ∃ t : ℤ, t ≠ 0 ∧ 1 + t • Y ∈ T)
    {S₀} (s₀ : C S₀) {a : ℤ} (na : a ≠ 0) (ha : 1 + single 0 1 a ∈ S₀) :
    ∃ T, C T ∧ 1 ∈ T := by
  obtain ⟨S1,s1,l1,b,nb,hb⟩ := continueAxis C grow s₀
    (k := 0) (l := 2) ha (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S2,s2,l2,c,nc,hc⟩ := continueAxis C grow s1
    (k := 1) (l := 2) hb (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S3,s3,l3,d,nd,hd⟩ := continueAxis C grow s2
    (k := 1) (l := 0) hc (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S4,s4,l4,e,ne,he⟩ := continueAxis C grow s3
    (k := 2) (l := 0) hd (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S5,s5,l5,f,nf,hf⟩ := continueAxis C grow s4
    (k := 2) (l := 1) he (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S6,s6,l6,hab⟩ := continueEdge C grow s5
    (k := 0) (l := 2) (b := b) (l5 (l4 (l3 (l2 (l1 ha))))) na (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S7,s7,l7,hbc⟩ := continueEdge C grow s6
    (k := 1) (l := 2) (b := c) (l6 (l5 (l4 (l3 (l2 hb))))) nb (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S8,s8,l8,hcd⟩ := continueEdge C grow s7
    (k := 1) (l := 0) (b := d) (l7 (l6 (l5 (l4 (l3 hc))))) nc (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S9,s9,l9,hde⟩ := continueEdge C grow s8
    (k := 2) (l := 0) (b := e) (l8 (l7 (l6 (l5 (l4 hd))))) nd (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S10,s10,l10,hef⟩ := continueEdge C grow s9
    (k := 2) (l := 1) (b := f) (l9 (l8 (l7 (l6 (l5 he))))) ne (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S11,s11,l11,hfa⟩ := continueEdge C grow s10
    (k := 0) (l := 1) (b := a) (l10 (l9 (l8 (l7 (l6 hf))))) nf (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨S11,s11,scaledHex S11
    na (l11 (l10 (l9 (l8 (l7 (l6 (l5 (l4 (l3 (l2 (l1 ha)))))))))))
    nb (l11 (l10 (l9 (l8 (l7 (l6 (l5 (l4 (l3 (l2 hb))))))))))
    nc (l11 (l10 (l9 (l8 (l7 (l6 (l5 (l4 (l3 hc)))))))))
    nd (l11 (l10 (l9 (l8 (l7 (l6 (l5 (l4 hd))))))))
    ne (l11 (l10 (l9 (l8 (l7 (l6 (l5 he)))))))
    nf (l11 (l10 (l9 (l8 (l7 (l6 hf))))))
    ?_ ?_ ?_ ?_ ?_ hfa⟩
  · obtain ⟨t,ht,h⟩ := hab
    exact ⟨t,ht,(l11 (l10 (l9 (l8 (l7 h)))))⟩
  · obtain ⟨t,ht,h⟩ := hbc
    exact ⟨t,ht,(l11 (l10 (l9 (l8 h))))⟩
  · obtain ⟨t,ht,h⟩ := hcd
    exact ⟨t,ht,(l11 (l10 (l9 h)))⟩
  · obtain ⟨t,ht,h⟩ := hde
    exact ⟨t,ht,(l11 (l10 h))⟩
  · obtain ⟨t,ht,h⟩ := hef
    exact ⟨t,ht,(l11 h)⟩

lemma inClosure (L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (m : Matrix (Fin 3) (Fin 3) ℤ) :
    m ∈ Subsemigroup.closure (toMat '' {x | x ∈ L}) ↔
    ∃ w : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ), w ≠ [] ∧ (∀ x ∈ w, x ∈ L) ∧ (w.map toMat).prod = m := by
  constructor
  · intro h
    induction h using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨y,hy,rfl⟩ := hx
      exact ⟨[y], by simp, by simpa using hy, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u,hu,fu,rfl⟩ := ha
      obtain ⟨v,hv,fv,rfl⟩ := hb
      refine ⟨u++v, by simp [hu], ?_, by simp [List.prod_append]⟩
      intro x hx
      exact (List.mem_append.mp hx).elim (fu x) (fv x)
  · rintro ⟨w,hw,fw,rfl⟩
    induction w with
    | nil => contradiction
    | cons x w ih =>
      have hx : toMat x ∈ Subsemigroup.closure (toMat '' {a | a ∈ L}) :=
        Subsemigroup.subset_closure ⟨x, fw x (by simp), rfl⟩
      rw [List.map_cons, List.prod_cons]
      by_cases ew : w = []
      · simpa [ew] using hx
      exact Subsemigroup.mul_mem _ hx (ih ew (fun y hy => fw y (List.mem_cons_of_mem x hy)))

lemma acyclicIff (L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) :
    IdentityProblem L ↔ L ≠ [] ∧ (∀ x ∈ L, (toMat x).det = 1) ∧
      1 ∈ Subsemigroup.closure (toMat '' {x | x ∈ L}) := by
  unfold IdentityProblem
  rw [wordIff L (fun m => m = 1),inClosure]

lemma insertEntry (L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (m : Matrix (Fin 3) (Fin 3) ℤ) :
    ∃ K : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ), (∀ a ∈ L, a ∈ K) ∧ toMat '' {x | x ∈ K} =
      insert m (toMat '' {x | x ∈ L}) := by
  let x : (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := (m 0 0, m 0 1, m 0 2, m 1 0, m 1 1, m 1 2, m 2 0, m 2 1, m 2 2)
  have hx : toMat x = m := tupleSpec _
  refine ⟨x :: L, fun a => List.mem_cons_of_mem x, ?_⟩
  have e : {a | a ∈ x :: L} = insert x {a | a ∈ L} := by ext; simp
  rw [e, Set.image_insert_eq, hx]

lemma missed {M : Type} [Ring M] {G : Set M} {Y : M}
    (safe : 1 ∉ Subsemigroup.closure G)
    (block : ∀ t : ℤ, t ≠ 0 → 1 ∈ Subsemigroup.closure (insert (1 + t • Y) G)) :
    ∀ t : ℤ, 1 + t • Y ∉ Subsemigroup.closure G := by
  intro t ht
  by_cases h : t = 0
  · exact safe (by simpa [h] using ht)
  apply safe
  apply (Subsemigroup.closure_le.mpr
    (Set.insert_subset ht Subsemigroup.subset_closure)) (block t h)

-- Unless the second certificate condition applies, a commuting shear
-- can be added while keeping the enlarged semigroup free of 1.
lemma pivot {C : Set (Matrix (Fin 3) (Fin 3) ℤ) → Prop}
    (avoid : ∀ G, C G → 1 ∉ Subsemigroup.closure G)
    (expand : ∀ G, C G → ∀ Y : Matrix (Fin 3) (Fin 3) ℤ, Y*Y = 0 →
      1 ∉ Subsemigroup.closure (insert (1+Y) G) → C (insert (1+Y) G))
    (failed : ∀ G, C G → ¬ (let S := Subsemigroup.closure G;
      ∃ X Y : Matrix (Fin 3) (Fin 3) ℤ, X ≠ 0 ∧ Y ≠ 0 ∧
        X*X = 0 ∧ Y*Y = 0 ∧ X*Y = 0 ∧ Y*X = 0 ∧ 1 + X ∈ S ∧
        (∀ t : ℤ, t ≠ 0 → 1 ∈ Subsemigroup.closure (insert (1 + t • Y) G)) ∧
        (∀ r s : ℤ, 1 + r • X + s • Y ∈ S → 0 < r)))
    {G} (hg : C G) {X Y : Matrix (Fin 3) (Fin 3) ℤ}
    (h : 1 + X ∈ Subsemigroup.closure G)
    (xx : X*X = 0) (yy : Y*Y = 0) (xy : X*Y = 0) (yx : Y*X = 0) (ny : Y ≠ 0) :
    ∃ t : ℤ, t ≠ 0 ∧ C (insert (1 + t • Y) G) := by
  by_contra! hn
  have b : ∀ t : ℤ, t ≠ 0 → 1 ∈ Subsemigroup.closure (insert (1 + t • Y) G) := by
    intro t ht
    by_contra no
    exact hn t ht (expand G hg _ (squareScale yy t) no)
  have nx : X ≠ 0 := by
    rintro rfl
    exact avoid G hg (by simpa using h)
  exact failed G hg ⟨X, Y, nx, ny, xx, yy, xy, yx, h, b,
    strictCut _ xx yx h (missed (avoid G hg) b)⟩

set_option maxHeartbeats 800000 in
lemma escape {C : Set (Matrix (Fin 3) (Fin 3) ℤ) → Prop}
    (avoid : ∀ G, C G → 1 ∉ Subsemigroup.closure G)
    (expand : ∀ G, C G → ∀ Y : Matrix (Fin 3) (Fin 3) ℤ, Y*Y = 0 →
      1 ∉ Subsemigroup.closure (insert (1+Y) G) → C (insert (1+Y) G))
    {G} (hg : C G) :
    (let S := Subsemigroup.closure G; ∀ φ : (Matrix (Fin 3) (Fin 3) ℤ) ≃ₐ[ℤ] (Matrix (Fin 3) (Fin 3) ℤ),
        let D := φ (Matrix.single 0 1 1)
        (∀ t : ℤ, 1 + t • D ∉ S) ∧
          (∀ t : ℤ, t ≠ 0 → 1 ∈ Subsemigroup.closure (insert (1 + t • D) G))) ∨
     ∃ G, C G ∧ (let S := Subsemigroup.closure G; ∃ X Y : Matrix (Fin 3) (Fin 3) ℤ, X ≠ 0 ∧ Y ≠ 0 ∧
        X*X = 0 ∧ Y*Y = 0 ∧ X*Y = 0 ∧ Y*X = 0 ∧ 1 + X ∈ S ∧
        (∀ t : ℤ, t ≠ 0 → 1 ∈ Subsemigroup.closure (insert (1 + t • Y) G)) ∧
        (∀ r s : ℤ, 1 + r • X + s • Y ∈ S → 0 < r)) := by
  by_cases h : ∀ φ : (Matrix (Fin 3) (Fin 3) ℤ) ≃ₐ[ℤ] (Matrix (Fin 3) (Fin 3) ℤ),
      ∀ t : ℤ, t ≠ 0 →
        1 ∈ Subsemigroup.closure (insert (1+t • φ (Matrix.single 0 1 1)) G)
  · left
    intro S φ D
    exact ⟨missed (avoid G hg) (h φ), h φ⟩
  right
  by_contra fail
  have bad := fun K (hk : C K) hp => fail ⟨K,hk,hp⟩
  push Not at h
  obtain ⟨φ,a,na,ha⟩ := h
  let f := φ.toAlgHom.toRingHom.toMonoidHom.toMulHom
  let D : Subsemigroup (Matrix (Fin 3) (Fin 3) ℤ) → Prop :=
    fun S => ∃ K, C K ∧ S = (Subsemigroup.closure K).comap f
  have grow : ∀ {S}, D S → ∀ {X Y : Matrix (Fin 3) (Fin 3) ℤ},
      1 + X ∈ S → X*X = 0 → Y*Y = 0 → X*Y = 0 → Y*X = 0 → Y ≠ 0 →
      ∃ T, D T ∧ S ≤ T ∧ ∃ t : ℤ, t ≠ 0 ∧ 1 + t • Y ∈ T := by
    rintro _ ⟨K,hk,rfl⟩ X Y p xx yy xy yx ny
    change φ (1+X) ∈ Subsemigroup.closure K at p
    rw [map_add, map_one] at p
    have preserve (A B : Matrix (Fin 3) (Fin 3) ℤ) (he : A*B=0) : φ A * φ B = 0 := by
      rw [← map_mul, he, map_zero]
    obtain ⟨t,nt,ht⟩ := pivot avoid expand bad hk p (preserve _ _ xx) (preserve _ _ yy)
      (preserve _ _ xy) (preserve _ _ yx) (by intro e; exact ny (φ.injective (e.trans (map_zero φ).symm)))
    let U := insert (1+t • φ Y) K
    refine ⟨(Subsemigroup.closure U).comap f, ⟨U,ht,rfl⟩, ?_, t,nt,?_⟩
    · intro x hx
      exact (Subsemigroup.closure_mono (Set.subset_insert _ _)) (show φ x ∈ Subsemigroup.closure K from hx)
    · change φ (1+t • Y) ∈ Subsemigroup.closure U
      rw [map_add, map_one, map_zsmul]
      exact Subsemigroup.subset_closure (Set.mem_insert _ _)
  let E : Matrix (Fin 3) (Fin 3) ℤ := Matrix.single 0 1 1
  have he : φ E * φ E = 0 := by
    have he' : E*E=0 := Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
    rw [← map_mul, he', map_zero]
  let U := insert (1+a • φ E) G
  have good : D ((Subsemigroup.closure U).comap f) :=
    ⟨U, expand G hg _ (squareScale he a) ha,rfl⟩
  have initial : 1 + Matrix.single 0 1 a ∈ (Subsemigroup.closure U).comap f := by
    have se : Matrix.single 0 1 a = a • E := by
      simp only [E, Matrix.smul_single, zsmul_eq_mul, Int.cast_id, mul_one]
    change φ (1+Matrix.single 0 1 a) ∈ Subsemigroup.closure U
    rw [se, map_add, map_one, map_zsmul]
    exact Subsemigroup.subset_closure (Set.mem_insert _ _)
  obtain ⟨_,⟨K,hk,rfl⟩,ho⟩ := saturate D grow good na initial
  change φ 1 ∈ Subsemigroup.closure K at ho
  exact avoid K hk (by rwa [map_one] at ho)

-- Keep every enlargement finite, valid, and containing the input.
lemma certificates {P Q : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × ℕ → Prop}
    (hp : ∀ L, L ≠ [] → (∀ x ∈ L, (toMat x).det = 1) →
      let G := toMat '' {x | x ∈ L}
      let S := Subsemigroup.closure G
      (∀ n, P (L,n) → 1 ∉ S) ∧
      ((∀ φ : (Matrix (Fin 3) (Fin 3) ℤ) ≃ₐ[ℤ] (Matrix (Fin 3) (Fin 3) ℤ),
        let D := φ (Matrix.single 0 1 1)
        (∀ t : ℤ, 1 + t • D ∉ S) ∧
          (∀ t : ℤ, t ≠ 0 → 1 ∈ Subsemigroup.closure (insert (1 + t • D) G))) →
        ∃ n, P (L,n)))
    (hq : ∀ L, L ≠ [] → (∀ x ∈ L, (toMat x).det = 1) →
      let G := toMat '' {x | x ∈ L}
      let S := Subsemigroup.closure G
      (∀ n, Q (L,n) → 1 ∉ S) ∧
      ((∃ X Y : Matrix (Fin 3) (Fin 3) ℤ, X ≠ 0 ∧ Y ≠ 0 ∧
        X*X = 0 ∧ Y*Y = 0 ∧ X*Y = 0 ∧ Y*X = 0 ∧ 1 + X ∈ S ∧
        (∀ t : ℤ, t ≠ 0 → 1 ∈ Subsemigroup.closure (insert (1 + t • Y) G)) ∧
        (∀ r s : ℤ, 1 + r • X + s • Y ∈ S → 0 < r)) →
        ∃ n, Q (L,n)))
    (L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (nl : L ≠ []) (dl : ∀ x ∈ L, (toMat x).det = 1)
    (safe : 1 ∉ Subsemigroup.closure (toMat '' {x | x ∈ L})) :
    ∃ K : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ), (∀ a ∈ L, a ∈ K) ∧
      (K ≠ [] ∧ ∀ x ∈ K, (toMat x).det = 1) ∧ ∃ n, P (K,n) ∨ Q (K,n) := by
  let C (G : Set (Matrix (Fin 3) (Fin 3) ℤ)) : Prop :=
    1 ∉ Subsemigroup.closure G ∧
      ∃ K : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ), (∀ a ∈ L, a ∈ K) ∧
        (K ≠ [] ∧ ∀ x ∈ K, (toMat x).det = 1) ∧ toMat '' {x | x ∈ K} = G
  have start : C (toMat '' {x | x ∈ L}) :=
    ⟨safe,L,fun _ h => h,⟨nl,dl⟩,rfl⟩
  have expand : ∀ G, C G → ∀ Y : Matrix (Fin 3) (Fin 3) ℤ, Y*Y = 0 →
      1 ∉ Subsemigroup.closure (insert (1+Y) G) → C (insert (1+Y) G) := by
    rintro _ ⟨_,K,lk,⟨nk,dk⟩,rfl⟩ Y hy h
    obtain ⟨J,kj,hj⟩ := insertEntry K (1+Y)
    refine ⟨h,J,fun a ha => kj a (lk a ha), ⟨?_,?_⟩,hj⟩
    · rintro rfl
      cases K with
      | nil => contradiction
      | cons x xs => simpa using kj x (by simp)
    · intro x hx
      have hm : toMat x ∈ toMat '' {a | a ∈ J} := ⟨x,hx,rfl⟩
      rw [hj] at hm
      rcases hm with he | ⟨y,hy',he⟩
      · rw [he]
        exact shearDet hy
      · rw [← he]
        exact dk y hy'
  rcases escape (C := C) (fun _ h => h.1) expand start with hl | ⟨G,⟨_,K,lk,v,rfl⟩,hk⟩
  · obtain ⟨n,h⟩ := (hp L nl dl).2 hl
    exact ⟨L,fun _ h => h,⟨nl,dl⟩,n,Or.inl h⟩
  · obtain ⟨n,h⟩ := (hq K v.1 v.2).2 hk
    exact ⟨K,lk,v,n,Or.inr h⟩

theorem main : H1 → H2 → type_of% @OMA.S_identity_problem_sl3z.main := by
  rintro ⟨P,hp,cp⟩ ⟨Q,hq,cq⟩
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  refine ⟨idRE,?_⟩
  let V := fun L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) => L ≠ [] ∧ ∀ x ∈ L, (toMat x).det = 1
  let F := fun (L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (w : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × ℕ) =>
    ¬ V L ∨ ((∀ a ∈ L, a ∈ w.1) ∧ V w.1 ∧ (P w ∨ Q w))
  have hf : PrimrecPred fun y : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × ℕ) => F y.1 y.2 := by
    refine (validPR.not.comp Primrec.fst).or (PrimrecPred.and ?_
      ((validPR.comp (Primrec.fst.comp Primrec.snd)).and ((hp.or hq).comp Primrec.snd)))
    refine forallListPR (p := fun y : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × ℕ) => fun x => x ∈ y.2.1)
      Primrec.fst ?_
    exact memPR (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  refine (existsRE (p := F) hf).of_eq ?_
  intro L
  rw [acyclicIff]
  constructor
  · rintro ⟨⟨K,n⟩,h⟩ ⟨nl,dl,hl⟩
    rcases h with hi | ⟨lk,⟨nk,dk⟩,h⟩
    · exact hi ⟨nl,dl⟩
    have hk : 1 ∈ Subsemigroup.closure (toMat '' {x | x ∈ K}) :=
      Subsemigroup.closure_mono (Set.image_mono (show {x | x ∈ L} ⊆ {x | x ∈ K}
        from fun x hx => lk x hx)) hl
    rcases h with h | h
    · exact (cp K nk dk).1 n h hk
    · exact (cq K nk dk).1 n h hk
  · intro no
    by_cases valid : V L
    · obtain ⟨K,lk,v,n,hn⟩ := certificates cp cq L valid.1 valid.2
        (fun hm => no ⟨valid.1,valid.2,hm⟩)
      exact ⟨(K,n), Or.inr ⟨lk,v,hn⟩⟩
    · exact ⟨([],0),Or.inl valid⟩

end OMA.R_identity_problem_sl3z_R1
