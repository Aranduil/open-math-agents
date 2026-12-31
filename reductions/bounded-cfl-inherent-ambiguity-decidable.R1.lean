import OMAStatements.S_bounded_cfl_inherent_ambiguity_decidable

-- Reduction bounded-cfl-inherent-ambiguity-decidable.R1 of Is inherent ambiguity decidable for bounded context-free languages?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_bounded_cfl_inherent_ambiguity_decidable_R1

open OMA.S_bounded_cfl_inherent_ambiguity_decidable

-- Directional reduction for bounded languages.
--
-- Take a finite family of sections covering all residues at one modulus.
-- Each section is also sampled on an affine ray family at arbitrarily
-- divisible scales. On the latter samples a simple linear piece limits
-- to a cone with certain open facets. The cones of a partition remain
-- disjoint on the sampled grid and have one common origin per section.
-- Splitting off all proper faces makes every cell relatively open.
--
-- Only a bound on the directions of such cells is requested in H3.
-- There is no bound assumed on denominators of coefficients, numbers
-- of pieces, bases of the original linear sets or their lattice indices.
-- We prove the finite base bound by reducing a half-open fundamental
-- box. Finally we glue the residue classes at the first modulus.
--
-- R is encoded by a positive grid spacing, the grid shift, and a list of
-- base and period-list pairs describing a semilinear set T R. The grid
-- acts on the argument x of T R by sending it to R.1 times x plus the
-- shift. Vector lists are padded with zeros and truncated to dimension d.
-- Injectivity of the additive map on natural coefficients expresses
-- independence of the period vectors by clearing rational denominators.

-- Ginsburg and Ullian, as stated in Koechlin, FSTTCS 2022, Theorem 10
-- and Remark 11. Use the full inverse image under the word expression.
-- No unique factorization into the given blocks is needed.
def H1 : Prop :=
  ∀ (G : EncCFG) (d : ℕ) (ws : List (List ℕ)), ValidCFG G → ws.length = d →
  let X := Fin d → ℕ
  let words := fun x : X =>
    (List.zipWith (fun u k => (List.replicate k u).flatten) ws (List.ofFn x)).flatten
  let S := {x : X | words x ∈ language G}
  let Good (k : ℕ) (P : (Fin k → ℕ) →+ X) :=
    let p := fun i : Fin k => P (Pi.single i 1)
    Function.Injective P ∧
    (∀ i a b c, a < b → b < c → p i a = 0 ∨ p i b = 0 ∨ p i c = 0) ∧
    (∀ i j a b c e, a < b → b < c → c < e →
      p i a = 0 ∨ p j b = 0 ∨ p i c = 0 ∨ p j e = 0)
  let Part (S : Set X) (L : Set X → Prop) :=
    ∃ A : Set (Set X), A.Finite ∧ (∀ x, x ∈ S ↔ ∃ U ∈ A, x ∈ U) ∧
      (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, L U
  (∀ w ∈ language G, ∃ x, w = words x) →
    ((∃ H, ValidCFG H ∧ IsUnambiguous H ∧ language H = language G) ↔
      Part S (fun U => ∃ (k : ℕ) (P : (Fin k → ℕ) →+ X) (b : X),
        Good k P ∧ U = {x | ∃ u, x = b + P u}))

-- Effective section data, with no ambiguity test. For the intended
-- construction, find a word bound and use the Parikh image of the
-- ordered inverse image. In a quantifier-free Presburger formula for S,
-- take m divisible by all congruence moduli. Substituting m x + r
-- leaves only finitely many possible thresholds since each r j < m.
-- The parameter sets for the thresholds are themselves semilinear.
-- Take m larger than all base spacings and divisible by each positive
-- period spacing. In a component containing (m,r), extend along a
-- period (M,v) with M positive. The ratio m/M is integral, and the
-- difference between r and (m/M)v accounts for the fixed shift w-z.
def H2 : Prop :=
  ∃ F : EncCFG → (ℕ × List (ℕ × List ℕ × List (List ℕ × List (List ℕ)))), Computable F ∧
  ∀ G, ValidCFG G → IsBoundedLang (language G) →
  let d := (F G).1
  let X := Fin d → ℕ
  let v := fun (l : List ℕ) (i : Fin d) => l.getD i.val 0
  let T := fun (R : (ℕ × List ℕ × List (List ℕ × List (List ℕ)))) =>
    {x : X | ∃ a ∈ R.2.2, ∃ u : Fin a.2.length → ℕ,
      x = v a.1 + ∑ i, u i • v (a.2.get i)}
  ∃ ws : List (List ℕ), ws.length = d ∧
  (let words := fun x : X =>
    (List.zipWith (fun u k => (List.replicate k u).flatten) ws (List.ofFn x)).flatten
  let S := {x : X | words x ∈ language G}
  (∀ w ∈ language G, ∃ x, w = words x) ∧
  let data := (F G).2
  (∃ m : ℕ, 0 < m ∧ ∀ r : X, (∀ j, r j < m) →
    ∃ R ∈ data, {x : X | m • x + r ∈ S} = T R) ∧
  (∀ R ∈ data, 0 < R.1 ∧ (∀ j, v R.2.1 j ≤ R.1) ∧
    ∃ w z : X, ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧
      ∀ x : X, x ∈ T R ↔ ∃ y ∈ S, n • (R.1 • x + v R.2.1) + w = y + z))

-- Geometric bound on a given grid. If there is a disjoint partition by
-- traces of relatively open simplicial cones with stratified generators,
-- there is one with direction coordinates bounded effectively in the data.
-- The multiplier s permits rational coefficients. Independent rescaling
-- of the columns does not change a cell.
def H3 : Prop :=
  ∃ bound : (ℕ × List (ℕ × List ℕ × List (List ℕ × List (List ℕ)))) → ℕ, Computable bound ∧ ∀ w,
  let d := w.1
  let X := Fin d → ℕ
  let v := fun (l : List ℕ) (i : Fin d) => l.getD i.val 0
  let T := fun (R : (ℕ × List ℕ × List (List ℕ × List (List ℕ)))) =>
    {x : X | ∃ a ∈ R.2.2, ∃ u : Fin a.2.length → ℕ,
      x = v a.1 + ∑ i, u i • v (a.2.get i)}
  let Good (k : ℕ) (P : (Fin k → ℕ) →+ X) :=
    let p := fun i : Fin k => P (Pi.single i 1)
    Function.Injective P ∧
    (∀ i a b c, a < b → b < c → p i a = 0 ∨ p i b = 0 ∨ p i c = 0) ∧
    (∀ i j a b c e, a < b → b < c → c < e →
      p i a = 0 ∨ p j b = 0 ∨ p i c = 0 ∨ p j e = 0)
  let Part (S : Set X) (L : Set X → Prop) :=
    ∃ A : Set (Set X), A.Finite ∧ (∀ x, x ∈ S ↔ ∃ U ∈ A, x ∈ U) ∧
      (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, L U
  let B := bound w
  let data := w.2
  let Cell (R : (ℕ × List ℕ × List (List ℕ × List (List ℕ)))) (test : ℕ → Prop) (U : Set X) :=
    ∃ (k : ℕ) (P : (Fin k → ℕ) →+ X), Good k P ∧
      (∀ i j, test (P (Pi.single i 1) j)) ∧
      U = {x | ∃ s : ℕ, 0 < s ∧ ∃ q,
        s • (R.1 • x + v R.2.1) = P q ∧ ∀ i, 0 < q i}
  ∀ R ∈ data, 0 < R.1 → (∀ j, v R.2.1 j ≤ R.1) →
    Part (T R) (Cell R (fun _ => True)) →
    Part (T R) (Cell R (fun a => a ≤ B))

-- A finite search verifiable by Presburger arithmetic. Independence bounds
-- k by d, each column lies in the B-box and each base is bounded by the
-- row sums. The candidate sets here have integral coefficients.
def H4 : Prop :=
  ∃ test : (ℕ × List (ℕ × List ℕ × List (List ℕ × List (List ℕ)))) × ℕ → Bool, Computable test ∧
  ∀ (w : (ℕ × List (ℕ × List ℕ × List (List ℕ × List (List ℕ))))) (B : ℕ),
  let d := w.1
  let X := Fin d → ℕ
  let v := fun (l : List ℕ) (i : Fin d) => l.getD i.val 0
  let T := fun (R : (ℕ × List ℕ × List (List ℕ × List (List ℕ)))) =>
    {x : X | ∃ a ∈ R.2.2, ∃ u : Fin a.2.length → ℕ,
      x = v a.1 + ∑ i, u i • v (a.2.get i)}
  let Good (k : ℕ) (P : (Fin k → ℕ) →+ X) :=
    let p := fun i : Fin k => P (Pi.single i 1)
    Function.Injective P ∧
    (∀ i a b c, a < b → b < c → p i a = 0 ∨ p i b = 0 ∨ p i c = 0) ∧
    (∀ i j a b c e, a < b → b < c → c < e →
      p i a = 0 ∨ p j b = 0 ∨ p i c = 0 ∨ p j e = 0)
  let Part (S : Set X) (L : Set X → Prop) :=
    ∃ A : Set (Set X), A.Finite ∧ (∀ x, x ∈ S ↔ ∃ U ∈ A, x ∈ U) ∧
      (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, L U
  test (w,B) = true ↔ ∀ R ∈ w.2, Part (T R) (fun U =>
      ∃ (k : ℕ) (P : (Fin k → ℕ) →+ X) (b : X), Good k P ∧
        (∀ i j, P (Pi.single i 1) j ≤ B) ∧ b ≤ P (fun _ => 1) ∧
        U = {x | ∃ u, x = b + P u})

-- Refining each member of a finite partition.
lemma refinePieces {X : Type} {S : Set X} (R : Set X → Prop)
    {A : Set (Set X)} (fa : A.Finite) (sa : ∀ x, x ∈ S ↔ ∃ U ∈ A, x ∈ U)
    (da : ∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V)
    (loc : ∀ U ∈ A, ∃ B : Set (Set X), B.Finite ∧
      (∀ x, x ∈ U ↔ ∃ V ∈ B, x ∈ V) ∧
      (∀ V ∈ B, ∀ W ∈ B, ∀ x ∈ V, x ∈ W → V = W) ∧ ∀ V ∈ B, R V) :
    ∃ B : Set (Set X), B.Finite ∧
      (∀ x, x ∈ S ↔ ∃ V ∈ B, x ∈ V) ∧
      (∀ V ∈ B, ∀ W ∈ B, ∀ x ∈ V, x ∈ W → V = W) ∧ ∀ V ∈ B, R V := by
  classical
  choose! B hf hs hd hr using loc
  refine ⟨⋃ U ∈ A, B U, fa.biUnion hf, ?_, ?_, ?_⟩
  · intro x
    rw [sa]
    constructor
    · rintro ⟨U,hU,hx⟩
      obtain ⟨V,hV,h⟩ := (hs U hU x).mp hx
      exact ⟨V, Set.mem_iUnion₂.mpr ⟨U,hU,hV⟩, h⟩
    · rintro ⟨V,hV,hx⟩
      obtain ⟨U,hU,h⟩ := Set.mem_iUnion₂.mp hV
      exact ⟨U, hU, (hs U hU x).mpr ⟨V,h,hx⟩⟩
  · intro V hV W hW x hv hw
    obtain ⟨U,hU,h⟩ := Set.mem_iUnion₂.mp hV
    obtain ⟨Z,hZ,g⟩ := Set.mem_iUnion₂.mp hW
    have e := da U hU Z hZ x ((hs U hU x).mpr ⟨V,h,hv⟩) ((hs Z hZ x).mpr ⟨W,g,hw⟩)
    subst Z
    exact hd U hU V h W g x hv hw
  · intro V hV
    obtain ⟨U,hU,h⟩ := Set.mem_iUnion₂.mp hV
    exact hr U hU V h

-- A single multiplier clears all the torsion in the quotient by H.
lemma clearLattice {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ, D ∣ m → ∀ z : Fin d → ℤ, ∀ N : ℕ,
      0 < N → N • z ∈ H → m • z ∈ H := by
  have liftMul : ∀ {a b : ℕ}, a ∣ b → ∀ z : Fin d → ℤ, a • z ∈ H → b • z ∈ H := by
    rintro a b ⟨t,rfl⟩ z h
    rw [mul_comm, mul_smul]
    exact H.nsmul_mem h _
  let K (n : ℕ) : AddSubgroup (Fin d → ℤ) := {
    carrier := {z | n.factorial • z ∈ H}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change _ • (x + y) ∈ H
      rw [smul_add]
      exact H.add_mem hx hy
    neg_mem' := by
      intro x hx
      change _ • (-x) ∈ H
      rw [smul_neg]
      exact H.neg_mem hx }
  let seq : ℕ →o Submodule ℤ (Fin d → ℤ) :=
    ⟨fun n => (K n).toIntSubmodule, fun _ _ h z => liftMul (Nat.factorial_dvd_factorial h) z⟩
  obtain ⟨i, hi⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance seq
  refine ⟨i.factorial, Nat.factorial_pos _, ?_⟩
  intro m hm z N hN hz
  apply liftMul hm
  change z ∈ seq i
  rw [hi (i+N) (by omega)]
  exact liftMul (Nat.dvd_factorial hN (Nat.le_add_left _ _)) z hz

lemma scaleInj {d n : ℕ} (hn : 0 < n) :
    Function.Injective (fun x : Fin d → ℕ => n • x) := by
  intro a b hab
  ext i
  exact Nat.eq_of_mul_eq_mul_left hn (congrFun hab i)

lemma clearDifferences {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ, D ∣ m → ∀ x y : Fin d → ℕ, ∀ N : ℕ,
      0 < N → ∀ u v, N • x + P v = N • y + P u →
      ∃ a b, m • x + P b = m • y + P a := by
  let E : (Fin d → ℕ) →+ (Fin d → ℤ) :=
    AddMonoidHom.mk' (fun x i => (x i : ℤ)) (by intros; ext; simp)
  have ei : Function.Injective E := by
    intro a b h
    ext i
    exact Int.ofNat_inj.mp (congrFun h i)
  let F := E.comp P
  let H : AddSubgroup (Fin d → ℤ) := {
    carrier := {z | ∃ u v, z = F u - F v}
    zero_mem' := ⟨0, 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨u,v,rfl⟩ ⟨s,t,rfl⟩
      exact ⟨u+s, v+t, by rw [map_add, map_add]; abel⟩
    neg_mem' := by
      rintro _ ⟨u,v,rfl⟩
      exact ⟨v,u, by abel⟩ }
  obtain ⟨D,hD,h⟩ := clearLattice H
  refine ⟨D,hD,?_⟩
  intro m hm x y N hN u v e
  have e' := congrArg E e
  simp only [map_add, map_nsmul] at e'
  have mem : N • (E x - E y) ∈ H := by
    refine ⟨u,v,?_⟩
    rw [smul_sub, sub_eq_sub_iff_add_eq_add]
    exact e'.trans (add_comm _ _)
  obtain ⟨a,b,hab⟩ := h m hm _ N hN mem
  refine ⟨a,b,ei ?_⟩
  rw [smul_sub, sub_eq_sub_iff_add_eq_add] at hab
  rw [map_add, map_add, map_nsmul, map_nsmul]
  exact hab.trans (add_comm _ _)

lemma periodsMono {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ)) :
    Monotone P := by
  intro u v h
  let w := fun i => v i - u i
  have e : v = u+w := by
    ext i
    exact (Nat.add_sub_of_le (h i)).symm
  rw [e, map_add]
  exact fun i => Nat.le_add_right _ _

-- All integral points in the half-open fundamental box are small.
lemma box_bound {d k m : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    (mp : 0 < m) {b r x : Fin d → ℕ} (hb : ∀ j, b j < m)
    {n : ℕ} (hn : 0 < n) {t : Fin k → ℕ} (ht : ∀ i, t i < n*m)
    (he : n • (m • x + r) = n • b + P t) :
    x ≤ P (fun _ => 1) := by
  have hm : t ≤ (n*m) • (fun _ => 1 : Fin k → ℕ) := by
    intro i
    change t i ≤ n*m*1
    rw [mul_one]
    exact (ht i).le
  have h := periodsMono P hm
  rw [map_nsmul] at h
  intro j
  have h1 : P t j ≤ (n*m) * P (fun _ => 1) j := h j
  have h2 : n * (m * x j + r j) = n * b j + P t j := congrFun he j
  have h3 := Nat.mul_lt_mul_of_pos_left (hb j) hn
  apply Nat.le_of_lt_succ
  apply (Nat.mul_lt_mul_left (Nat.mul_pos hn mp)).mp
  rw [Nat.mul_succ]
  rw [Nat.mul_add, ← Nat.mul_assoc] at h2
  omega

lemma box_split {d k m : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    (mp : 0 < m) {b r x : Fin d → ℕ} (hr : ∀ j, r j < m + b j)
    {n : ℕ} (hn : 0 < n) {t : Fin k → ℕ}
    (he : n • (m • x + r) = n • b + P t) :
    ∃ (c : Fin d → ℕ) (q u : Fin k → ℕ), x = c + P q ∧
      (∀ i, u i < n*m) ∧ n • (m • c + r) = n • b + P u := by
  let q := fun i => t i / (n*m)
  let u := fun i => t i % (n*m)
  have hnm := Nat.mul_pos hn mp
  have eu : t = (n*m) • q + u := funext fun i => (Nat.div_add_mod (t i) (n*m)).symm
  rw [eu, map_add, map_nsmul] at he
  have le : P q ≤ x := by
    intro j
    have hi : n * (m * x j + r j) = n * b j + ((n*m) * P q j + P u j) := congrFun he j
    have hlt := Nat.mul_lt_mul_of_pos_left (hr j) hn
    rw [Nat.mul_add] at hlt
    rw [Nat.mul_add, ← Nat.mul_assoc] at hi
    apply Nat.le_of_lt_succ
    apply (Nat.mul_lt_mul_left hnm).mp
    rw [Nat.mul_succ]
    omega
  let c := fun i => x i - P q i
  have hx : x = c + P q := funext fun j => (Nat.sub_add_cancel (le j)).symm
  refine ⟨c,q,u,hx,fun i => Nat.mod_lt _ hnm,?_⟩
  rw [hx, smul_add m c, add_right_comm (m • c), smul_add, ← mul_smul,
      add_comm ((n*m) • P q), ← add_assoc] at he
  exact add_right_cancel he

lemma box_add {d k m n : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    {b r c : Fin d → ℕ} {t : Fin k → ℕ}
    (he : n • (m • c + r) = n • b + P t) (q : Fin k → ℕ) :
    n • (m • (c + P q) + r) = n • b + P ((n*m) • q + t) := by
  rw [smul_add m c, add_right_comm (m • c), smul_add, he, map_add, map_nsmul, mul_smul]
  abel

lemma box_unique {d k m : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    (inj : Function.Injective P) (mp : 0 < m)
    {b r c c' : Fin d → ℕ} {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    {t t' q q' : Fin k → ℕ} (ht : ∀ i, t i < n*m) (ht' : ∀ i, t' i < n'*m)
    (he : n • (m • c + r) = n • b + P t)
    (he' : n' • (m • c' + r) = n' • b + P t')
    (hx : c + P q = c' + P q') : c = c' := by
  have e := box_add P he q
  have f := box_add P he' q'
  rw [hx] at e
  have key : n' • ((n*m) • q + t) = n • ((n'*m) • q' + t') := by
    apply inj
    rw [map_nsmul, map_nsmul]
    apply add_left_cancel (a := n' • n • b)
    rw [← smul_add, ← e, smul_comm n' n, f, smul_add, smul_comm n' n]
  have eq : q = q' := by
    funext i
    have a : n' * (n*m * q i + t i) = n * (n'*m * q' i + t' i) := congrFun key i
    have l : n' * t i < n' * (n*m) := Nat.mul_lt_mul_of_pos_left (ht i) hn'
    have l' : n * t' i < n * (n'*m) := Nat.mul_lt_mul_of_pos_left (ht' i) hn
    have pos := Nat.mul_pos hn' (Nat.mul_pos hn mp)
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc n' (n*m), ← Nat.mul_assoc n (n'*m),
      mul_left_comm n n' m] at a
    rw [mul_left_comm n n' m] at l'
    have hdiv := congrArg (fun z => z / (n'*(n*m))) a
    rw [Nat.mul_add_div pos, Nat.mul_add_div pos, Nat.div_eq_of_lt l,
      Nat.div_eq_of_lt l', add_zero, add_zero] at hdiv
    exact hdiv
  rw [eq] at hx
  exact add_right_cancel hx

-- Fractional coefficients determine a bounded, disjoint list of integral bases.
lemma boxPartition {d k m : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    (inj : Function.Injective P) (mp : 0 < m) {b r : Fin d → ℕ}
    (hb : ∀ j, b j < m) (hr : ∀ j, r j < m + b j)
    (R : Set (Fin d → ℕ) → Prop)
    (ok : ∀ c, c ≤ P (fun _ => 1) → R {x | ∃ q, x = c + P q}) :
    ∃ A : Set (Set (Fin d → ℕ)), A.Finite ∧
      (∀ x, (∃ n : ℕ, 0 < n ∧ ∃ t, n • (m • x + r) = n • b + P t) ↔ ∃ U ∈ A, x ∈ U) ∧
      (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, R U := by
  let C : Set (Fin d → ℕ) := {c | ∃ n : ℕ, 0 < n ∧ ∃ t : Fin k → ℕ,
    (∀ i, t i < n*m) ∧ n • (m • c + r) = n • b + P t}
  let f := fun c : Fin d → ℕ => {x | ∃ q, x = c + P q}
  have sub : C ⊆ Set.Iic (P (fun _ => 1)) := by
    rintro c ⟨n,hn,t,ht,he⟩
    exact box_bound P mp hb hn ht he
  refine ⟨f '' C, ((Set.finite_Iic _).subset sub).image _, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨n,hn,t,he⟩
      obtain ⟨c,q,u,hx,hu,ec⟩ := box_split P mp hr hn he
      exact ⟨f c, ⟨c,⟨n,hn,u,hu,ec⟩,rfl⟩, q, hx⟩
    · rintro ⟨_,⟨c,⟨n,hn,t,_,he⟩,rfl⟩,q,rfl⟩
      exact ⟨n,hn,_,box_add P he q⟩
  · rintro _ ⟨c,⟨n,hn,t,ht,he⟩,rfl⟩ _ ⟨v,⟨l,hl,s,hs,hf⟩,rfl⟩ x ⟨q,hq⟩ ⟨z,hz⟩
    exact congrArg f (box_unique P inj mp hn hl ht hs he hf (hq.symm.trans hz))
  · rintro _ ⟨c,hc,rfl⟩
    exact ok c (sub hc)

lemma residue_unique {d m : ℕ} (mp : 0 < m) {r s x y : Fin d → ℕ}
    (hr : ∀ j, r j < m) (hs : ∀ j, s j < m)
    (e : m • x + r = m • y + s) : r = s ∧ x = y := by
  have he : r = s := by
    funext i
    have h : m*x i + r i = m*y i + s i := congrFun e i
    have g := congrArg (fun z => z % m) h
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (hr i), Nat.mod_eq_of_lt (hs i)] at g
    exact g
  subst s
  exact ⟨rfl, scaleInj mp (add_right_cancel e)⟩

-- A partition on each residue lifts, including the sections that are empty.
lemma glueResidues {d m : ℕ} {S : Set (Fin d → ℕ)} (mp : 0 < m)
    (R : Set (Fin d → ℕ) → Prop)
    (loc : ∀ r : Fin d → ℕ, (∀ j, r j < m) →
      ∃ B : Set (Set (Fin d → ℕ)), B.Finite ∧
        (∀ x, m • x + r ∈ S ↔ ∃ U ∈ B, x ∈ U) ∧
        (∀ U ∈ B, ∀ V ∈ B, ∀ x ∈ U, x ∈ V → U = V) ∧
        ∀ U ∈ B, R ((fun x => m • x + r) '' U)) :
    ∃ A : Set (Set (Fin d → ℕ)), A.Finite ∧
      (∀ x, x ∈ S ↔ ∃ U ∈ A, x ∈ U) ∧
      (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, R U := by
  classical
  choose! B fb sb db rb using loc
  let E := {r : Fin d → ℕ | ∀ j, r j < m}
  have fe : E.Finite :=
    (Set.finite_Iic (fun _ : Fin d => m)).subset (fun _ h i => (h i).le)
  let g := fun (r : Fin d → ℕ) (U : Set (Fin d → ℕ)) => (fun x => m • x + r) '' U
  refine ⟨⋃ r ∈ E, g r '' B r, fe.biUnion (fun r hr => (fb r hr).image _), ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      let q := fun i => x i / m
      let r := fun i => x i % m
      have hr : r ∈ E := fun i => Nat.mod_lt _ mp
      have he : m • q + r = x := funext fun i => Nat.div_add_mod _ _
      obtain ⟨U,hU,hq⟩ := (sb r hr q).mp (he.symm ▸ hx : m • q + r ∈ S)
      exact ⟨g r U,Set.mem_iUnion₂.mpr ⟨r,hr,U,hU,rfl⟩,q,hq,he⟩
    · rintro ⟨V,hV,hx⟩
      obtain ⟨r,hr,U,hU,rfl⟩ := Set.mem_iUnion₂.mp hV
      obtain ⟨q,hq,rfl⟩ := hx
      exact (sb r hr q).mpr ⟨U,hU,hq⟩
  · intro V hV W hW x hv hw
    obtain ⟨r,hr,U,hU,rfl⟩ := Set.mem_iUnion₂.mp hV
    obtain ⟨s,hs,Y,hY,rfl⟩ := Set.mem_iUnion₂.mp hW
    obtain ⟨q,hq,h⟩ := hv
    obtain ⟨z,hz,f⟩ := hw
    obtain ⟨rfl,rfl⟩ := residue_unique mp hr hs (h.trans f.symm)
    exact congrArg (g r) (db r hr U hU Y hY q hq hz)
  · intro V hV
    obtain ⟨r,hr,U,hU,rfl⟩ := Set.mem_iUnion₂.mp hV
    exact rb r hr U hU

lemma liftLinear {d k m : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    (b r : Fin d → ℕ) :
    (fun x => m • x + r) '' {x | ∃ u, x = b + P u} =
    {x | ∃ u, x = (m • b + r) + (m • P) u} := by
  ext x
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨u, by dsimp only; rw [smul_add, add_right_comm]; rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,⟨u,rfl⟩,by dsimp only; rw [smul_add, add_right_comm]; rfl⟩

-- A common factor takes care of finitely many bases and indices simultaneously.
lemma commonFactor {Y : Type} {A : Set Y} (ha : A.Finite)
    (R : Y → ℕ → Prop)
    (h : ∀ a ∈ A, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m → R a m) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ, 0 < m → D ∣ m → ∀ a ∈ A, R a m := by
  classical
  choose! n hn hr using h
  refine ⟨∏ a ∈ ha.toFinset, n a, Finset.prod_pos ?_, ?_⟩
  · exact fun a h => hn a (ha.mem_toFinset.mp h)
  · intro m hm hD a ha'
    exact hr a ha' m hm ((Finset.dvd_prod_of_mem n (ha.mem_toFinset.mpr ha')).trans hD)

-- Divisibility is directed: two required moduli can be replaced by their product.
lemma oftenPiece {Y : Type} {A : Set Y} (ha : A.Finite)
    {Q : Y → ℕ → Prop}
    (h : ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧ ∃ a ∈ A, Q a n) :
    ∃ a ∈ A, ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧ Q a n := by
  by_contra! bad
  have block : ∀ a ∈ A, ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → D ∣ n → ¬ Q a n := by
    intro a ha'
    obtain ⟨D,hD,H⟩ := bad a ha'
    exact ⟨D,hD,H⟩
  obtain ⟨D,hD,H⟩ := commonFactor ha (fun a n => ¬ Q a n) block
  obtain ⟨n,hn,hd,a,ha',he⟩ := h D hD
  exact H n hn hd a ha' he

-- Two visits comparable in all period coefficients give a positive multiple
-- of the speed in the period monoid. This includes the rank zero case.
lemma raySpeed {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    {x w b : Fin d → ℕ}
    (h : ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧ ∃ t, n • x + w = b + P t) :
    ∃ s : ℕ, 0 < s ∧ ∃ q, s • x = P q := by
  have unb : ∀ i : ℕ, ∃ n : ℕ, i < n ∧ ∃ t, n • x + w = b + P t := by
    intro i
    obtain ⟨n,hn,hd,he⟩ := h (i+1) (Nat.succ_pos _)
    exact ⟨n,Nat.le_of_dvd hn hd,he⟩
  choose N hN t he using unb
  let f : ℕ → ℕ := Nat.rec 0 (fun _ a => N a)
  have hf : StrictMono f := strictMono_nat_of_lt_succ (fun i => hN (f i))
  obtain ⟨i,j,hij,le⟩ := wellQuasiOrdered_le (fun i => t (f i))
  have lt : N (f i) < N (f j) := hf (Nat.succ_lt_succ hij)
  let q := fun a => t (f j) a - t (f i) a
  have eq : t (f j) = t (f i) + q := funext fun a => (Nat.add_sub_of_le (le a)).symm
  refine ⟨N (f j) - N (f i),Nat.sub_pos_of_lt lt,q,?_⟩
  have g := he (f j)
  rw [eq,map_add,← add_assoc,← he (f i)] at g
  apply add_left_cancel (a := N (f i) • x + w)
  rw [← g, add_right_comm, ← add_smul, Nat.add_sub_of_le lt.le]

-- If the ray visits the linear set at arbitrarily divisible parameters,
-- its constant displacement is a difference of periods.
lemma rayOffset {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    {x w b : Fin d → ℕ}
    (h : ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧ ∃ t, n • x + w = b + P t) :
    ∃ a c, w + P c = b + P a := by
  obtain ⟨s,hs,q,hq⟩ := raySpeed P h
  obtain ⟨_,_,⟨l,rfl⟩,t,ht⟩ := h s hs
  refine ⟨t,l • q,?_⟩
  rw [map_nsmul, ← hq, ← mul_smul, mul_comm, add_comm]
  exact ht

lemma rayInterior {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    (inj : Function.Injective P) {w b : Fin d → ℕ} {a c : Fin k → ℕ}
    (off : w + P c = b + P a) {x : Fin d → ℕ}
    (h : ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧ ∃ t, n • x + w = b + P t) :
    ∃ s : ℕ, 0 < s ∧ ∃ q, s • x = P q ∧ ∀ i, a i < c i → 0 < q i := by
  obtain ⟨s,hs,q,hq⟩ := raySpeed P h
  obtain ⟨_,hn,⟨l,rfl⟩,t,ht⟩ := h s hs
  refine ⟨s,hs,q,hq,?_⟩
  have e : l • q + a = t + c := by
    apply inj
    rw [map_add, map_add, map_nsmul, ← hq, ← mul_smul, mul_comm]
    apply add_left_cancel (a := b)
    rw [← add_assoc b (P t), ← ht, add_assoc _ w, off]
    ac_rfl
  intro i hi
  have eq : l*q i + a i = t i + c i := congrFun e i
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad, Nat.mul_zero] at eq
  omega

lemma rayEventually {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    {w b : Fin d → ℕ} {a c : Fin k → ℕ} (off : w + P c = b + P a)
    {x : Fin d → ℕ}
    (h : ∃ s : ℕ, 0 < s ∧ ∃ q, s • x = P q ∧ ∀ i, a i < c i → 0 < q i) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → D ∣ n → ∃ t, n • x + w = b + P t := by
  obtain ⟨s,hs,q,hq,hpos⟩ := h
  let M := Finset.univ.sup c + 1
  have hp : 0 < M := Nat.succ_pos _
  refine ⟨s*M,Nat.mul_pos hs hp,?_⟩
  rintro _ hn ⟨l,rfl⟩
  have hl : 0 < l := Nat.pos_of_mul_pos_left hn
  have hc : c ≤ (M*l) • q + a := by
    intro i
    change c i ≤ M*l*q i + a i
    by_cases hle : a i < c i
    · have hi : c i ≤ Finset.univ.sup c := Finset.le_sup (Finset.mem_univ i)
      have g : c i ≤ M := Nat.le_succ_of_le hi
      have u := Nat.le_mul_of_pos_right M hl
      have v := Nat.le_mul_of_pos_right (M*l) (hpos i hle)
      omega
    · omega
  let t := fun i => ((M*l) • q + a) i - c i
  have ht : (M*l) • q + a = t + c := funext fun i => (Nat.sub_add_cancel (hc i)).symm
  refine ⟨t,add_right_cancel (b := P c) ?_⟩
  rw [add_assoc _ w, off, add_assoc b (P t), ← map_add, ← ht, map_add, map_nsmul,
    ← hq, ← mul_smul, mul_comm (M*l) s, Nat.mul_assoc s]
  abel

lemma eventuallyOften {Q : ℕ → Prop}
    (h : ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → D ∣ n → Q n) :
    ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧ Q n := by
  obtain ⟨a,ha,g⟩ := h
  intro D hD
  exact ⟨D*a,Nat.mul_pos hD ha,dvd_mul_right _ _,g _ (Nat.mul_pos hD ha) (dvd_mul_left _ _)⟩

-- A single affine ray family has a common origin for all its limit cones.
lemma directionalPartition {d : ℕ} {S T : Set (Fin d → ℕ)}
    (L C : Set (Fin d → ℕ) → Prop) (f : (Fin d → ℕ) → (Fin d → ℕ))
    (w z : Fin d → ℕ)
    (ray : ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧
      ∀ x, x ∈ T ↔ ∃ y ∈ S, n • f x + w = y + z)
    (step : ∀ U, L U →
      ∃ (k : ℕ) (P : (Fin k → ℕ) →+ (Fin d → ℕ)) (b : Fin d → ℕ),
        Function.Injective P ∧ U = {x | ∃ u, x = b + P u} ∧
        ∀ J : Set (Fin k), C {x | ∃ s : ℕ, 0 < s ∧ ∃ q,
          s • f x = P q ∧ ∀ i ∈ J, 0 < q i})
    (part : ∃ A : Set (Set (Fin d → ℕ)), A.Finite ∧
      (∀ x, x ∈ S ↔ ∃ U ∈ A, x ∈ U) ∧
      (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, L U) :
    ∃ B : Set (Set (Fin d → ℕ)), B.Finite ∧
      (∀ x, x ∈ T ↔ ∃ U ∈ B, x ∈ U) ∧
      (∀ U ∈ B, ∀ V ∈ B, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ B, C U := by
  classical
  obtain ⟨A,fa,sa,da,la⟩ := part
  let visit := fun (U : Set (Fin d → ℕ)) (x : Fin d → ℕ) (n : ℕ) =>
    ∃ y ∈ U, n • f x + w = y + z
  let V := fun U => {x | ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧ visit U x n}
  let A' := {U ∈ A | (V U).Nonempty}
  have sub : A' ⊆ A := fun _ hu => hu.1
  have live : ∀ U ∈ A', C (V U) ∧
      ∀ x ∈ V U, ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → D ∣ n → visit U x n := by
    intro U hU
    obtain ⟨k,P,b,inj,eq,hc⟩ := step U (la U hU.1)
    have iffV : ∀ x n, visit U x n ↔ ∃ t, n • f x + w = (b+z) + P t := by
      intro x n
      unfold visit
      rw [eq]
      constructor
      · rintro ⟨_,⟨t,rfl⟩,e⟩
        exact ⟨t,e.trans (add_right_comm _ _ _)⟩
      · rintro ⟨t,e⟩
        exact ⟨_,⟨t,rfl⟩,e.trans (add_right_comm _ _ _)⟩
    have convertV : ∀ x ∈ V U, ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧
        ∃ t, n • f x + w = (b+z) + P t := by
      intro x hx D hD
      obtain ⟨n,hn,hd,g⟩ := hx D hD
      exact ⟨n,hn,hd,(iffV x n).mp g⟩
    obtain ⟨x₀,h₀⟩ := hU.2
    obtain ⟨a,c,hoff⟩ := rayOffset P (convertV x₀ h₀)
    let J := {i | a i < c i}
    let W := {x | ∃ s : ℕ, 0 < s ∧ ∃ q, s • f x = P q ∧ ∀ i ∈ J, 0 < q i}
    have vw : V U ⊆ W := fun x hx => rayInterior P inj hoff (convertV x hx)
    have ev : ∀ x ∈ W, ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → D ∣ n → visit U x n := by
      intro x hx
      obtain ⟨D,hD,g⟩ := rayEventually P (x := f x) hoff hx
      exact ⟨D,hD,fun n hn hd => (iffV x n).mpr (g n hn hd)⟩
    have e : V U = W := Set.Subset.antisymm vw (fun x hx => eventuallyOften (ev x hx))
    exact ⟨e.symm ▸ (show C W from hc J),fun x hx => ev x (vw hx)⟩
  refine ⟨V '' A', (fa.subset sub).image _, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have existsU : ∃ U ∈ A, x ∈ V U := by
        apply oftenPiece (Q := fun U n => visit U x n) fa
        intro D hD
        obtain ⟨n,hn,hd,g⟩ := ray D hD
        obtain ⟨y,hy,he⟩ := (g x).mp hx
        obtain ⟨U,hU,hu⟩ := (sa y).mp hy
        exact ⟨n,hn,hd,U,hU,y,hu,he⟩
      obtain ⟨U,hU,hu⟩ := existsU
      exact ⟨V U,⟨U,⟨hU,x,hu⟩,rfl⟩,hu⟩
    · rintro ⟨_,⟨U,hU,rfl⟩,hx⟩
      obtain ⟨D,hD,g⟩ := (live U hU).2 x hx
      obtain ⟨n,hn,hd,h⟩ := ray D hD
      obtain ⟨y,hy,he⟩ := g n hn hd
      exact (h x).mpr ⟨y,(sa y).mpr ⟨U,hU.1,hy⟩,he⟩
  · rintro _ ⟨U,hU,rfl⟩ _ ⟨Y,hY,rfl⟩ x hx hy
    obtain ⟨D,hD,g⟩ := (live U hU).2 x hx
    obtain ⟨n,hn,hd,y,hy',he⟩ := hy D hD
    obtain ⟨u,hu,hf⟩ := g n hn hd
    have e : u = y := add_right_cancel (hf.symm.trans he)
    subst u
    exact congrArg V (da U hU.1 Y hY.1 y hu hy')
  · rintro _ ⟨U,hU,rfl⟩
    exact (live U hU).1

-- Integral speeds in a rational cone have a common denominator. Moreover,
-- clearing it preserves the strict positivity of every coefficient.
lemma positiveShift {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    (inj : Function.Injective P) :
    ∃ D : ℕ, 0 < D ∧ (∀ j, P (fun _ => 1) j < D) ∧
      ∀ z : Fin d → ℕ,
      (∃ n : ℕ, 0 < n ∧ ∃ q, n • z = P q ∧ ∀ i, 0 < q i) ↔
        ∃ h : ℕ, 0 < h ∧ ∃ t, h • (D • z) = h • P (fun _ => 1) + P t := by
  let e : Fin k → ℕ := fun _ => 1
  obtain ⟨a,ha,clear⟩ := clearDifferences P
  let D := a * (Finset.univ.sup (P e) + 1)
  have hd : 0 < D := Nat.mul_pos ha (Nat.succ_pos _)
  have ha' : a ∣ D := dvd_mul_right _ _
  refine ⟨D,hd,?_,?_⟩
  · intro j
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := P e) (Finset.mem_univ j)))
      (Nat.le_of_dvd hd (dvd_mul_left _ _))
  intro z
  constructor
  · rintro ⟨n,hn,q,hq,hpos⟩
    obtain ⟨u,v,hu⟩ := clear D ha' z 0 n hn q 0 (by simp [hq])
    rw [smul_zero, zero_add] at hu
    have he : D • q + n • v = n • u := by
      apply inj
      rw [map_add,map_nsmul,map_nsmul,map_nsmul,← hq,← hu,smul_add,smul_comm D n]
    have hv : ∀ i, v i < u i := by
      intro i
      have hi : D*q i + n*v i = n*u i := congrFun he i
      have gt := Nat.mul_pos hd (hpos i)
      exact (Nat.mul_lt_mul_left hn).mp (by omega)
    let t := fun i => u i - (1 + v i)
    have g : u = e + t + v := by
      funext i
      change u i = 1 + (u i - (1 + v i)) + v i
      have := hv i
      omega
    rw [g,map_add,map_add] at hu
    exact ⟨1,by decide,t,by simpa using (add_right_cancel hu : D • z = P e + P t)⟩
  · rintro ⟨h,hh,t,he⟩
    refine ⟨h*D,Nat.mul_pos hh hd,h • e + t,?_,?_⟩
    · rw [mul_smul,he,map_add,map_nsmul]
    · intro i
      change 0 < h * 1 + t i
      omega

lemma strictToBoxes {d k m : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    (inj : Function.Injective P) (mp : 0 < m) {r : Fin d → ℕ} (hr : ∀ j, r j ≤ m)
    (R : Set (Fin d → ℕ) → Prop)
    (ok : ∀ c, c ≤ P (fun _ => 1) → R {x | ∃ q, x = c + P q}) :
    ∃ A : Set (Set (Fin d → ℕ)), A.Finite ∧
      (∀ x : Fin d → ℕ, (∃ n : ℕ, 0 < n ∧ ∃ t, n • (m • x + r) = P t ∧ ∀ i, 0 < t i) ↔
        ∃ U ∈ A, x ∈ U) ∧
      (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, R U := by
  classical
  let e : Fin k → ℕ := fun _ => 1
  by_cases empty : ¬ ∃ (x : Fin d → ℕ) (n : ℕ), 0 < n ∧ ∃ t,
      n • (m • x + r) = P t ∧ ∀ i, 0 < t i
  · refine ⟨∅,Set.finite_empty,?_,by simp,by simp⟩
    intro x
    exact iff_of_false (fun h => empty ⟨x,h⟩) (by simp)
  obtain ⟨x,n,hn,t,he,_⟩ := Classical.byContradiction empty
  obtain ⟨D,hd,hb,shift⟩ := positiveShift P inj
  have pos := Nat.mul_pos hd mp
  have small : ∀ j, P e j < D*m :=
    fun j => lt_of_lt_of_le (hb j) (Nat.le_mul_of_pos_right _ mp)
  have fit : ∀ j, (D • r) j < D*m + P e j := by
    intro j
    change D * r j < D * m + P e j
    rcases (hr j).lt_or_eq with lt|eq
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt hd) (Nat.le_add_right _ _)
    have ht : t ≤ Finset.univ.sup t • e := by
      intro i
      change t i ≤ Finset.univ.sup t * 1
      rw [mul_one]
      exact Finset.le_sup (Finset.mem_univ i)
    have h := periodsMono P ht
    rw [map_nsmul] at h
    have hi : P t j ≤ Finset.univ.sup t * P e j := h j
    have hj : n * (m * x j + r j) = P t j := congrFun he j
    have hp : 0 < P t j := hj ▸ Nat.mul_pos hn (by omega)
    have hp' : 0 < P e j := Nat.pos_of_mul_pos_left (hp.trans_le hi)
    rw [eq]
    omega
  obtain ⟨A,fa,sa,da,ra⟩ := boxPartition P inj pos small fit R ok
  refine ⟨A,fa,?_,da,ra⟩
  intro y
  have g := shift (m • y + r)
  simp only [smul_add D,← mul_smul D m] at g
  exact g.trans (sa y)

-- Keep exactly the columns with positive coefficients. Reindexing also
-- handles the zero-dimensional face, where there are no retained columns.
lemma selectColumns {k : ℕ} (J : Set (Fin k)) :
    ∃ (l : ℕ) (E : (Fin l → ℕ) →+ (Fin k → ℕ)), Function.Injective E ∧
      (∀ i : Fin l, ∃ j : Fin k, E (Pi.single i 1) = Pi.single j 1) ∧
      ∀ q : Fin k → ℕ, (∀ i, 0 < q i ↔ i ∈ J) ↔
        ∃ u, (∀ a, 0 < u a) ∧ q = E u := by
  classical
  let l := Fintype.card J
  let e : J ≃ Fin l := Fintype.equivFin J
  let E : (Fin l → ℕ) →+ (Fin k → ℕ) := {
    toFun := fun u i => if h : i ∈ J then u (e ⟨i,h⟩) else 0
    map_zero' := by ext i; simp
    map_add' := by
      intro a b
      ext i
      by_cases h : i ∈ J <;> simp [h] }
  have ev : ∀ u (i : Fin k), E u i = if h : i ∈ J then u (e ⟨i,h⟩) else 0 :=
    fun _ _ => rfl
  have read : ∀ u (a : Fin l), E u (e.symm a).val = u a := by
    intro u a
    rw [ev, dif_pos (e.symm a).property]
    simp
  refine ⟨l,E,?_,?_,?_⟩
  · intro u v h
    funext a
    rw [← read u a,h,read]
  · intro i
    refine ⟨(e.symm i).val,?_⟩
    funext j
    by_cases h : j ∈ J
    · have eq : e ⟨j,h⟩ = i ↔ j = (e.symm i).val := by
        rw [← e.eq_symm_apply, Subtype.ext_iff]
      simp only [ev,dif_pos h,Pi.single_apply,eq]
    · have ne : j ≠ (e.symm i).val := fun he => h (he.symm ▸ (e.symm i).property)
      rw [ev,dif_neg h,Pi.single_apply,if_neg ne]
  · intro q
    constructor
    · intro h
      refine ⟨fun a => q (e.symm a).val,fun a => (h _).mpr (e.symm a).property,?_⟩
      funext i
      by_cases hi : i ∈ J
      · rw [ev,dif_pos hi]
        simp
      · rw [ev,dif_neg hi]
        exact Nat.eq_zero_of_not_pos (fun g => hi ((h i).mp g))
    · rintro ⟨u,hu,rfl⟩ i
      by_cases h : i ∈ J <;> simp [ev,h,hu]

lemma splitFaces {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ))
    (inj : Function.Injective P) (f : (Fin d → ℕ) → (Fin d → ℕ)) (J : Set (Fin k))
    (L : Set (Fin d → ℕ) → Prop)
    (ok : ∀ (l : ℕ) (Q : (Fin l → ℕ) →+ (Fin d → ℕ)), Function.Injective Q →
      (∀ i, ∃ j, Q (Pi.single i 1) = P (Pi.single j 1)) →
      L {x | ∃ s : ℕ, 0 < s ∧ ∃ q, s • f x = Q q ∧ ∀ i, 0 < q i}) :
    ∃ A : Set (Set (Fin d → ℕ)), A.Finite ∧
      (∀ x, (∃ s : ℕ, 0 < s ∧ ∃ q, s • f x = P q ∧ ∀ i ∈ J, 0 < q i) ↔
        ∃ U ∈ A, x ∈ U) ∧
      (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, L U := by
  classical
  let F := fun K : Set (Fin k) => {x | ∃ s : ℕ, 0 < s ∧ ∃ q,
    s • f x = P q ∧ ∀ i, 0 < q i ↔ i ∈ K}
  refine ⟨F '' {K | J ⊆ K}, (Set.toFinite _).image _, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨s,hs,q,eq,hq⟩
      exact ⟨_,⟨{i | 0 < q i},fun i hi => hq i hi,rfl⟩,s,hs,q,eq,fun _ => Iff.rfl⟩
    · rintro ⟨_,⟨K,hK,rfl⟩,s,hs,q,eq,hq⟩
      exact ⟨s,hs,q,eq,fun i hi => (hq i).mpr (hK hi)⟩
  · rintro _ ⟨K,_,rfl⟩ _ ⟨I,_,rfl⟩ x ⟨s,hs,q,eq,hq⟩ ⟨t,ht,u,eu,hu⟩
    have he : t • q = s • u := by
      apply inj
      rw [map_nsmul,map_nsmul,← eq,← eu,smul_comm t s]
    apply congrArg F
    ext i
    rw [← hq,← hu]
    have hi : t*q i = s*u i := congrFun he i
    exact ⟨fun h => Nat.pos_of_mul_pos_left (hi ▸ Nat.mul_pos ht h),
      fun h => Nat.pos_of_mul_pos_left (hi.symm ▸ Nat.mul_pos hs h)⟩
  · rintro _ ⟨K,_,rfl⟩
    obtain ⟨l,E,ei,col,supp⟩ := selectColumns K
    have eq : F K = {x | ∃ s : ℕ, 0 < s ∧ ∃ q, s • f x = (P.comp E) q ∧ ∀ i, 0 < q i} := by
      ext x
      constructor
      · rintro ⟨s,hs,q,he,hq⟩
        obtain ⟨u,hu,rfl⟩ := (supp q).mp hq
        exact ⟨s,hs,u,he,hu⟩
      · rintro ⟨s,hs,q,he,hq⟩
        exact ⟨s,hs,E q,he,(supp _).mpr ⟨q,hq,rfl⟩⟩
    rw [eq]
    apply ok l (P.comp E) (inj.comp ei)
    intro i
    obtain ⟨j,hj⟩ := col i
    exact ⟨j,congrArg P hj⟩

-- Compare disjoint linear decompositions with bounded tests on a finite
-- family of sections. One fixed modulus suffices for the reverse implication.
lemma criterion (d B : ℕ) (data : List (ℕ × List ℕ × List (List ℕ × List (List ℕ))))
    (S : Set (Fin d → ℕ)) :
  let X := Fin d → ℕ
  let v := fun (l : List ℕ) (i : Fin d) => l.getD i.val 0
  let T := fun (R : (ℕ × List ℕ × List (List ℕ × List (List ℕ)))) =>
    {x : X | ∃ a ∈ R.2.2, ∃ u : Fin a.2.length → ℕ,
      x = v a.1 + ∑ i, u i • v (a.2.get i)}
  let Good (k : ℕ) (P : (Fin k → ℕ) →+ X) :=
    let p := fun i : Fin k => P (Pi.single i 1)
    Function.Injective P ∧
    (∀ i a b c, a < b → b < c → p i a = 0 ∨ p i b = 0 ∨ p i c = 0) ∧
    (∀ i j a b c e, a < b → b < c → c < e →
      p i a = 0 ∨ p j b = 0 ∨ p i c = 0 ∨ p j e = 0)
  let Part (S : Set X) (L : Set X → Prop) :=
    ∃ A : Set (Set X), A.Finite ∧ (∀ x, x ∈ S ↔ ∃ U ∈ A, x ∈ U) ∧
      (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, L U
  let Cell (R : (ℕ × List ℕ × List (List ℕ × List (List ℕ)))) (test : ℕ → Prop) (U : Set X) :=
    ∃ (k : ℕ) (P : (Fin k → ℕ) →+ X), Good k P ∧
      (∀ i j, test (P (Pi.single i 1) j)) ∧
      U = {x | ∃ s : ℕ, 0 < s ∧ ∃ q,
        s • (R.1 • x + v R.2.1) = P q ∧ ∀ i, 0 < q i}
  let L : Set X → Prop := (fun U => ∃ (k : ℕ) (P : (Fin k → ℕ) →+ X) (b : X),
        Good k P ∧ U = {x | ∃ u, x = b + P u})
  let Small : Set X → Prop := (fun U =>
      ∃ (k : ℕ) (P : (Fin k → ℕ) →+ X) (b : X), Good k P ∧
        (∀ i j, P (Pi.single i 1) j ≤ B) ∧ b ≤ P (fun _ => 1) ∧
        U = {x | ∃ u, x = b + P u})
  ((∃ m : ℕ, 0 < m ∧ ∀ r : X, (∀ j, r j < m) →
    ∃ R ∈ data, {x : X | m • x + r ∈ S} = T R) ∧
  (∀ R ∈ data, 0 < R.1 ∧ (∀ j, v R.2.1 j ≤ R.1) ∧
    ∃ w z : X, ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧
      ∀ x : X, x ∈ T R ↔ ∃ y ∈ S, n • (R.1 • x + v R.2.1) + w = y + z)) →
  (∀ R ∈ data, 0 < R.1 → (∀ j, v R.2.1 j ≤ R.1) →
    Part (T R) (Cell R (fun _ => True)) →
    Part (T R) (Cell R (fun a => a ≤ B))) →
  (Part S L ↔ ∀ R ∈ data, Part (T R) Small) := by
  intro X v T Good Part Cell L Small stable slopes
  let Face (M : ℕ) (v : X) (U : Set X) :=
    ∃ (k : ℕ) (P : (Fin k → ℕ) →+ X) (J : Set (Fin k)), Good k P ∧
      U = {x | ∃ s : ℕ, 0 < s ∧ ∃ q,
        s • (M • x + v) = P q ∧ ∀ i ∈ J, 0 < q i}
  constructor
  · intro hp R hR
    obtain ⟨hM,hr,w,z,ray⟩ := stable.2 R hR
    have hpart : Part (T R) (Face R.1 (v R.2.1)) := by
      refine directionalPartition L (Face R.1 (v R.2.1))
        (fun x => R.1 • x + v R.2.1) w z ray ?_ hp
      rintro _ ⟨k,P,b,hP,rfl⟩
      exact ⟨k,P,b,hP.1,rfl,fun J => ⟨k,P,J,hP,rfl⟩⟩
    have opened : Part (T R) (Cell R (fun _ => True)) := by
      obtain ⟨D,fd,sd,dd,cd⟩ := hpart
      refine refinePieces (Cell R (fun _ => True)) fd sd dd ?_
      intro U hU
      obtain ⟨k,P,J,hP,rfl⟩ := cd U hU
      refine splitFaces P hP.1 (fun x => R.1 • x + v R.2.1) J (Cell R (fun _ => True)) ?_
      intro l Q inj cols
      refine ⟨l,Q,⟨inj,?_,?_⟩,fun _ _ => trivial,rfl⟩
      · intro i a b c hab hbc
        obtain ⟨u,hu⟩ := cols i
        simp only [hu]
        exact hP.2.1 u a b c hab hbc
      · intro i j a b c e hab hbc hce
        obtain ⟨u,hu⟩ := cols i
        obtain ⟨t,ht⟩ := cols j
        simp only [hu,ht]
        exact hP.2.2 u t a b c e hab hbc hce
    obtain ⟨A,fa,sa,da,ca⟩ := slopes R hR hM hr opened
    refine refinePieces Small fa sa da ?_
    intro U hU
    obtain ⟨k,P,hP,hB,rfl⟩ := ca U hU
    exact strictToBoxes P hP.1 hM hr Small (fun c hc => ⟨k,P,c,hP,hB,hc,rfl⟩)
  · intro tests
    obtain ⟨m,hm,hs⟩ := stable.1
    refine glueResidues hm L ?_
    intro r hr
    obtain ⟨R,hR,he⟩ := hs r hr
    have hp := tests R hR
    rw [← he] at hp
    obtain ⟨A,fa,sa,da,ca⟩ := hp
    refine ⟨A,fa,sa,da,?_⟩
    intro U hU
    obtain ⟨k,P,b,hP,_,_,rfl⟩ := ca U hU
    refine ⟨k,m • P,m • b + r,?_,liftLinear P b r⟩
    obtain ⟨inj,sp,nc⟩ := hP
    have zeros : ∀ (i : Fin k) (j : Fin d),
        (m • P) (Pi.single i 1) j = 0 ↔ P (Pi.single i 1) j = 0 := by
      intro i j
      change m * P (Pi.single i 1) j = 0 ↔ _
      simp [hm.ne']
    refine ⟨fun _ _ e => inj (scaleInj hm e),?_,?_⟩
    · intro i a b c hab hbc
      simpa only [zeros] using sp i a b c hab hbc
    · intro i j a b c e hab hbc hce
      simpa only [zeros] using nc i j a b c e hab hbc hce

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_bounded_cfl_inherent_ambiguity_decidable.main := by
  rintro gu ⟨F,hF,hdata⟩ ⟨bound,hb,hcone⟩ ⟨test,ht,hcheck⟩
  refine ⟨fun G => !(test (F G,bound (F G))),
    Primrec.not.to_comp.comp (ht.comp (hF.pair (hb.comp hF))),?_⟩
  intro G hG hL
  obtain ⟨ws,len,cover,stable⟩ := hdata G hG hL
  let S := {x : Fin (F G).1 → ℕ | (List.zipWith (fun u k => (List.replicate k u).flatten)
    ws (List.ofFn x)).flatten ∈ language G}
  have he : (∃ H, ValidCFG H ∧ IsUnambiguous H ∧ language H = language G) ↔
      test (F G,bound (F G)) = true :=
    (gu G _ ws hG len cover).trans
      ((criterion _ _ _ S stable (hcone (F G))).trans (hcheck _ _).symm)
  unfold IsInherentlyAmbiguous
  rw [he]
  exact (show ∀ b : Bool, (!b) = true ↔ ¬ b = true by decide) _

end OMA.R_bounded_cfl_inherent_ambiguity_decidable_R1
