import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1

/-!
Fold the closed transposition balls along the right action of a single
swap p. Each orbit has one even representative g. Its neighbours are
the even x with g*p*x⁻¹ a transposition, including the loop x=g.
A selected vertex has just the loop selected. Every omitted vertex
has two selected neighbours. Join each such pair by an edge.
Lifting is possible exactly when no edge is spanned by an even walk.

Source problem: Fang and Xia, arXiv:2506.00360, Conjecture 4.1,
identity plus transpositions. Flipping any union of components gives
another tiling. The one-point counting argument of @dynamicwebpaige
in the ancestor R1.H1.R1 then forces even fibre counts separately
on each such union.
-/

-- Credit: @kumagi

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R2

open OMA.S_arxiv_2506_00360 Equiv Perm Relation

/-- Component parity, proved below by switching the two choices
on an arbitrary union of connected components. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ p ∈ transpositions n,
    let N := fun g x : SymmetricGroup n => g*p*x⁻¹ ∈ transpositions n
    ∀ E : Set (SymmetricGroup n), (∀ x ∈ E, sign x = 1) →
      (∀ g, sign g = 1 → g ∈ E → ∀ x ∈ E, N g x → x = g) →
      (∀ g, sign g = 1 → g ∉ E → ∃ x y, x ≠ y ∧
        ∀ z, z ∈ E ∧ N g z ↔ z = x ∨ z = y) →
      let R := fun x y => x ∈ E ∧ y ∈ E ∧ x ≠ y ∧
        ∃ g, sign g = 1 ∧ g ∉ E ∧ N g x ∧ N g y
      (¬ ∃ x y, R x y ∧ ReflTransGen (fun u v => ∃ z, R u z ∧ R z v) x y) →
      ∀ U : Set (SymmetricGroup n), U ⊆ E →
        (∀ x y, R x y → x ∈ U → y ∈ U) →
        ∀ i j : Fin n, Even {x : SymmetricGroup n | (x ∈ U ∨ x*p ∈ U) ∧ x i = j}.ncard

/-- Remaining odd-walk problem, restricted to supports satisfying
the parity test on all unions of components. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n → Even n →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n / 2) * Nat.factorial (n - n / 2) →
    ∃ p ∈ transpositions n,
    let N := fun g x : SymmetricGroup n => g*p*x⁻¹ ∈ transpositions n
    ∀ E : Set (SymmetricGroup n), (∀ x ∈ E, sign x = 1) →
      (∀ g, sign g = 1 → g ∈ E → ∀ x ∈ E, N g x → x = g) →
      (∀ g, sign g = 1 → g ∉ E → ∃ x y, x ≠ y ∧
        ∀ z, z ∈ E ∧ N g z ↔ z = x ∨ z = y) →
      let R := fun x y => x ∈ E ∧ y ∈ E ∧ x ≠ y ∧
        ∃ g, sign g = 1 ∧ g ∉ E ∧ N g x ∧ N g y
      (∀ U : Set (SymmetricGroup n), U ⊆ E →
        (∀ x y, R x y → x ∈ U → y ∈ U) →
        ∀ i j : Fin n, Even {x : SymmetricGroup n | (x ∈ U ∨ x*p ∈ U) ∧ x i = j}.ncard) →
      ∃ x y, R x y ∧ ReflTransGen (fun u v => ∃ z, R u z ∧ R z v) x y

/-- Even walks preserve the orientation bit. Conversely, compare
even reachability classes to orient all pairs at once. -/
lemma oddWalk {α : Type} (R : α → α → Prop) (sym : ∀ x y, R x y → R y x) :
    (¬ ∃ x y, R x y ∧ ReflTransGen (fun u v => ∃ z, R u z ∧ R z v) x y) ↔
    ∃ c : α → Prop, ∀ x y, R x y → (c x ↔ ¬ c y) := by
  classical
  let S := fun u v => ∃ z, R u z ∧ R z v
  let D := ReflTransGen S
  constructor
  · intro no
    have same (x y z : α) (h : R x y) (k : R y z) : D x = D z := by
      have a : D x z := ReflTransGen.single ⟨y,h,k⟩
      have b : D z x := ReflTransGen.single ⟨y,sym _ _ k,sym _ _ h⟩
      funext t
      exact propext ⟨fun e => b.trans e,fun e => a.trans e⟩
    let c := fun x => ∃ y, R x y ∧ WellOrderingRel (D x) (D y)
    have test (x y : α) (h : R x y) : c x ↔ WellOrderingRel (D x) (D y) := by
      refine ⟨?_,fun e => ⟨y,h,e⟩⟩
      rintro ⟨z,k,lt⟩
      rwa [same z x y (sym _ _ k) h] at lt
    refine ⟨c,?_⟩
    intro x y h
    have ne : D x ≠ D y := by
      intro e
      apply no
      refine ⟨x,y,h,?_⟩
      change D x y
      rw [e]
    rw [test x y h,test y x (sym _ _ h)]
    exact ⟨fun lt => asymm lt,fun h =>
      (trichotomous_of WellOrderingRel (D x) (D y)).resolve_right (not_or.mpr ⟨ne,h⟩)⟩
  · rintro ⟨c,hc⟩ ⟨x,y,h,walk⟩
    have even (a b) (e : D a b) : c a ↔ c b := by
      induction e with
      | refl => exact Iff.rfl
      | tail _ step ih =>
        obtain ⟨z,r,t⟩ := step
        exact ih.trans ((hc _ _ r).trans ((not_congr (hc _ _ t)).trans not_not))
    have := even x y walk
    have := hc x y h
    tauto

variable {n : ℕ}

lemma swapSign {p : SymmetricGroup n} (hp : p ∈ transpositions n) : sign p = -1 := by
  obtain ⟨i,j,hij,rfl⟩ := hp
  exact sign_swap hij

lemma swapInv {p : SymmetricGroup n} (hp : p ∈ transpositions n) : p⁻¹ = p := by
  obtain ⟨i,j,_,rfl⟩ := hp
  exact swap_inv _ _

lemma loop {p : SymmetricGroup n} (hp : p ∈ transpositions n) (g : SymmetricGroup n) :
    g*p*g⁻¹ ∈ transpositions n := by
  obtain ⟨i,j,hij,rfl⟩ := hp
  refine ⟨g i,g j,g.injective.ne hij,?_⟩
  rw [mul_swap_eq_swap_mul,mul_inv_cancel_right]

lemma evenNbr {p g x : SymmetricGroup n} (hp : p ∈ transpositions n)
    (hg : sign g = 1) (h : g*p*x⁻¹ ∈ transpositions n) : sign x = 1 := by
  have eq := swapSign h
  rw [map_mul,map_mul,hg,one_mul,swapSign hp,map_inv] at eq
  simpa using eq

lemma pointwise (Y : Set (SymmetricGroup n)) :
    (∀ g, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1*ty.2 = g) ↔
    ∀ g, ∃! x, x ∈ Y ∧ (x = g ∨ g*x⁻¹ ∈ transpositions n) := by
  have mem (g x : SymmetricGroup n) :
      g*x⁻¹ ∈ insert 1 (transpositions n) ↔ x = g ∨ g*x⁻¹ ∈ transpositions n := by
    rw [Set.mem_insert_iff,mul_inv_eq_one,eq_comm]
  constructor
  · intro h g
    obtain ⟨⟨t,x⟩,⟨ht,hx,e⟩,u⟩ := h g
    change t*x = g at e
    refine ⟨x,⟨hx,(mem g x).mp ?_⟩,?_⟩
    · rwa [← e,mul_inv_cancel_right]
    · rintro z ⟨hz,m⟩
      exact congrArg Prod.snd (u (g*z⁻¹,z) ⟨(mem g z).mpr m,hz,mul_inv_cancel_right _ _⟩)
  · intro h g
    obtain ⟨x,⟨hx,m⟩,u⟩ := h g
    refine ⟨(g*x⁻¹,x),⟨(mem g x).mpr m,hx,mul_inv_cancel_right _ _⟩,?_⟩
    rintro ⟨t,z⟩ ⟨ht,hz,e⟩
    change t*z = g at e
    have zx := u z ⟨hz,(mem g z).mp (by rwa [← e,mul_inv_cancel_right])⟩
    subst z
    rw [← e,mul_inv_cancel_right]

lemma twice {p : SymmetricGroup n} (hp : p ∈ transpositions n) (g : SymmetricGroup n) :
    g*p*p = g := by
  simpa only [swapInv hp] using mul_inv_cancel_right g p

lemma changeVar {p : SymmetricGroup n} (hp : p ∈ transpositions n) (P : SymmetricGroup n → Prop) :
    (∃! x, P x) ↔ ∃! x, P (x*p) := by
  constructor
  · rintro ⟨x,hx,u⟩
    refine ⟨x*p,by simpa only [twice hp] using hx,?_⟩
    intro z hz
    rw [← u (z*p) hz,twice hp]
  · rintro ⟨x,hx,u⟩
    refine ⟨x*p,hx,?_⟩
    intro z hz
    rw [← u (z*p) (by simpa only [twice hp] using hz),twice hp]

lemma recenter {α : Type} (g w : α) (P N : α → Prop)
    (ng : N g) (nw : ¬ N w) (dis : P w → ¬ P g) :
    (∃! x, P x ∧ (x = w ∨ N x)) ↔
      ∃! x, N x ∧ (P x ∨ (x = g ∧ P w)) := by
  by_cases hw : P w
  · constructor
    · intro h
      refine ⟨g,⟨ng,Or.inr ⟨rfl,hw⟩⟩,?_⟩
      rintro z ⟨nz,hz|hz⟩
      · have eq : z = w := h.unique ⟨hz,Or.inr nz⟩ ⟨hw,Or.inl rfl⟩
        exact (nw (eq ▸ nz)).elim
      · exact hz.1
    · intro h
      refine ⟨w,⟨hw,Or.inl rfl⟩,?_⟩
      rintro z ⟨pz,eq|nz⟩
      · exact eq
      · have eq : z = g := h.unique ⟨nz,Or.inl pz⟩ ⟨ng,Or.inr ⟨rfl,hw⟩⟩
        exact (dis hw (eq ▸ pz)).elim
  · apply existsUnique_congr
    intro x
    by_cases e : x = w
    · simp [e,hw]
    · simp [e,hw,and_comm]

lemma foldBalls {p : SymmetricGroup n} (hp : p ∈ transpositions n) (Y : Set (SymmetricGroup n))
    (dis : ∀ g, g ∈ Y → g*p ∉ Y) :
    (∀ g, ∃! x, x ∈ Y ∧ (x = g ∨ g*x⁻¹ ∈ transpositions n)) ↔
    ∀ g, sign g = 1 →
      (∃! x, g*p*x⁻¹ ∈ transpositions n ∧ (x ∈ Y ∨ (x = g ∧ g*p ∈ Y))) ∧
      (∃! x, g*p*x⁻¹ ∈ transpositions n ∧ (x*p ∈ Y ∨ (x = g ∧ g ∈ Y))) := by
  let cov := fun g : SymmetricGroup n => ∃! x, x ∈ Y ∧ (x = g ∨ g*x⁻¹ ∈ transpositions n)
  have a (g) : cov (g*p) ↔
      ∃! x, g*p*x⁻¹ ∈ transpositions n ∧ (x ∈ Y ∨ (x = g ∧ g*p ∈ Y)) := by
    apply recenter g (g*p) (fun x => x ∈ Y) (fun x => g*p*x⁻¹ ∈ transpositions n)
      (loop hp g) _ (fun h m => dis g m h)
    intro h
    have := swapSign h
    simp at this
  have b (g) : cov g ↔
      ∃! x, g*p*x⁻¹ ∈ transpositions n ∧ (x*p ∈ Y ∨ (x = g ∧ g ∈ Y)) := by
    unfold cov
    rw [changeVar hp]
    have e (x : SymmetricGroup n) : x*p = g ↔ x = g*p :=
      ⟨fun h => by rw [← h,twice hp],fun h => by rw [h,twice hp]⟩
    simp only [e,mul_inv_rev,swapInv hp,← mul_assoc]
    have m := recenter g (g*p) (fun x => x*p ∈ Y)
      (fun x => g*p*x⁻¹ ∈ transpositions n) (loop hp g)
      (by intro h; have := swapSign h; simp at this)
      (by rw [twice hp]; exact dis g)
    simpa only [twice hp] using m
  constructor
  · exact fun h g _ => ⟨(a g).mp (h _),(b g).mp (h _)⟩
  · intro h g
    rcases Int.units_eq_one_or (sign g) with even|odd
    · exact (b g).mpr (h g even).2
    · have e : sign (g*p) = 1 := by rw [map_mul,odd,swapSign hp]; simp
      have z := (a (g*p)).mpr (h _ e).1
      rwa [twice hp] at z

set_option maxHeartbeats 1300000 in
lemma project {p : SymmetricGroup n} (hp : p ∈ transpositions n) (Y : Set (SymmetricGroup n))
    (tile : ∀ g, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1*ty.2 = g) :
    let N := fun g x : SymmetricGroup n => g*p*x⁻¹ ∈ transpositions n
    ∃ E : Set (SymmetricGroup n), (∀ x ∈ E, sign x = 1) ∧
      (∀ g, sign g = 1 → g ∈ E → ∀ x ∈ E, N g x → x = g) ∧
      (∀ g, sign g = 1 → g ∉ E → ∃ x y, x ≠ y ∧
        ∀ z, z ∈ E ∧ N g z ↔ z = x ∨ z = y) ∧
      ∃ c : SymmetricGroup n → Prop, ∀ x y, x ∈ E → y ∈ E → x ≠ y →
        ∀ g, sign g = 1 → g ∉ E → N g x → N g y → (c x ↔ ¬ c y) := by
  intro N
  have cov := (pointwise Y).mp tile
  let E := {x : SymmetricGroup n | sign x = 1 ∧ (x ∈ Y ∨ x*p ∈ Y)}
  have dis (g) (hy : g ∈ Y) (hy' : g*p ∈ Y) : False := by
    have eq := (cov (g*p)).unique (y₁ := g) (y₂ := g*p)
      ⟨hy,Or.inr (loop hp g)⟩ ⟨hy',Or.inl rfl⟩
    have : p = 1 := mul_left_cancel (eq.symm.trans (mul_one g).symm)
    have u := swapSign hp
    rw [this,map_one] at u
    contradiction
  have folded := (foldBalls hp Y dis).mp cov
  refine ⟨E,fun _ hx => hx.1,?_,?_,fun x => x ∈ Y,?_⟩
  · intro g hg ge x xe h
    obtain ⟨a,b⟩ := folded g hg
    rcases xe.2 with left|right
    · exact a.unique ⟨h,Or.inl left⟩ ⟨loop hp g,by have := ge.2; tauto⟩
    · exact b.unique ⟨h,Or.inl right⟩ ⟨loop hp g,by have := ge.2; tauto⟩
  · intro g hg ge
    have l : g ∉ Y := fun h => ge ⟨hg,Or.inl h⟩
    have r : g*p ∉ Y := fun h => ge ⟨hg,Or.inr h⟩
    obtain ⟨⟨x,⟨nx,xh⟩,ux⟩,⟨y,⟨ny,yh⟩,uy⟩⟩ := folded g hg
    have hx := xh.resolve_right (fun e => r e.2)
    have hy := yh.resolve_right (fun e => l e.2)
    refine ⟨x,y,fun e => dis y (e ▸ hx) hy,?_⟩
    intro z
    constructor
    · rintro ⟨⟨_,m|m⟩,nz⟩
      · exact Or.inl (ux z ⟨nz,Or.inl m⟩)
      · exact Or.inr (uy z ⟨nz,Or.inl m⟩)
    · rintro (rfl|rfl)
      · exact ⟨⟨evenNbr hp hg nx,Or.inl hx⟩,nx⟩
      · exact ⟨⟨evenNbr hp hg ny,Or.inr hy⟩,ny⟩
  · intro x y ex ey ne g hg _ nx ny
    obtain ⟨a,b⟩ := folded g hg
    constructor
    · intro hx hy
      exact ne (a.unique ⟨nx,Or.inl hx⟩ ⟨ny,Or.inl hy⟩)
    · intro no
      by_contra hx
      exact ne (b.unique ⟨nx,Or.inl (ex.2.resolve_left hx)⟩ ⟨ny,Or.inl (ey.2.resolve_left no)⟩)

lemma orient {α : Type} (g : α) (N E c : α → Prop) (ng : N g)
    (one : E g → ∀ x, E x → N x → x = g)
    (two : ¬ E g → ∃ x y, x ≠ y ∧ ∀ z, E z ∧ N z ↔ z = x ∨ z = y)
    (opp : ¬ E g → ∀ x y, E x → E y → x ≠ y → N x → N y → (c x ↔ ¬ c y)) :
    ∃! x, N x ∧ ((E x ∧ c x) ∨ (x = g ∧ E g ∧ ¬ c g)) := by
  classical
  by_cases h : E g
  · refine ⟨g,⟨ng,by tauto⟩,?_⟩
    rintro z ⟨nz,⟨ez,_⟩|⟨e,_⟩⟩
    · exact one h z ez nz
    · exact e
  obtain ⟨x,y,ne,all⟩ := two h
  obtain ⟨ex,nx⟩ := (all x).mpr (Or.inl rfl)
  obtain ⟨ey,ny⟩ := (all y).mpr (Or.inr rfl)
  have o := opp h x y ex ey ne nx ny
  by_cases cx : c x
  · refine ⟨x,⟨nx,Or.inl ⟨ex,cx⟩⟩,?_⟩
    rintro z ⟨nz,⟨ez,cz⟩|⟨_,eg,_⟩⟩
    · exact ((all z).mp ⟨ez,nz⟩).resolve_right (fun e => o.mp cx (e ▸ cz))
    · exact (h eg).elim
  · refine ⟨y,⟨ny,Or.inl ⟨ey,by tauto⟩⟩,?_⟩
    rintro z ⟨nz,⟨ez,cz⟩|⟨_,eg,_⟩⟩
    · exact ((all z).mp ⟨ez,nz⟩).resolve_left (fun e => cx (e ▸ cz))
    · exact (h eg).elim

theorem liftBy {p : SymmetricGroup n} (hp : p ∈ transpositions n) :
    let N := fun g x : SymmetricGroup n => g*p*x⁻¹ ∈ transpositions n
    ∀ E : Set (SymmetricGroup n), (∀ x ∈ E, sign x = 1) →
      (∀ g, sign g = 1 → g ∈ E → ∀ x ∈ E, N g x → x = g) →
      (∀ g, sign g = 1 → g ∉ E → ∃ x y, x ≠ y ∧
        ∀ z, z ∈ E ∧ N g z ↔ z = x ∨ z = y) →
      let R := fun x y => x ∈ E ∧ y ∈ E ∧ x ≠ y ∧
        ∃ g, sign g = 1 ∧ g ∉ E ∧ N g x ∧ N g y
      ∀ c : SymmetricGroup n → Prop, (∀ x y, R x y → (c x ↔ ¬ c y)) →
      let Y := {x | (x ∈ E ∧ c x) ∨ (x*p ∈ E ∧ ¬ c (x*p))}
      ∀ g, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1*ty.2 = g := by
  intro N E even one two R c hc Y
  have pair (x) (h : sign x = 1) :
      (x ∈ Y ↔ x ∈ E ∧ c x) ∧ (x*p ∈ Y ↔ x ∈ E ∧ ¬ c x) := by
    have he : x*p ∉ E := by
      intro m
      have eq := even _ m
      rw [map_mul,h,swapSign hp,one_mul] at eq
      contradiction
    simp [Y,he,twice hp]
  have dis (g) (m : g ∈ Y) (l : g*p ∈ Y) : False := by
    rcases Int.units_eq_one_or (sign g) with e|e
    · exact ((pair g e).2.mp l).2 ((pair g e).1.mp m).2
    · have h := pair (g*p) (by rw [map_mul,e,swapSign hp]; simp)
      rw [twice hp] at h
      exact (h.2.mp m).2 (h.1.mp l).2
  have cov : ∀ g, ∃! x, x ∈ Y ∧ (x = g ∨ g*x⁻¹ ∈ transpositions n) := by
    apply (foldBalls hp Y dis).mpr
    intro g hg
    have opp (ge : g ∉ E) (x y) (ex : x ∈ E) (ey : y ∈ E) (ne : x ≠ y)
        (nx : N g x) (ny : N g y) : c x ↔ ¬ c y :=
      hc _ _ ⟨ex,ey,ne,g,hg,ge,nx,ny⟩
    constructor
    · refine (existsUnique_congr ?_).mp
        (orient g (N g) (· ∈ E) c (loop hp g) (one g hg) (two g hg) opp)
      intro x
      by_cases e : g*p*x⁻¹ ∈ transpositions n
      · rw [(pair x (evenNbr hp hg e)).1,(pair g hg).2]
      · simp [N,e]
    · refine (existsUnique_congr ?_).mp
        (orient g (N g) (· ∈ E) (fun x => ¬ c x) (loop hp g) (one g hg) (two g hg)
          (by intro ge x y ex ey ne nx ny; exact not_congr (opp ge x y ex ey ne nx ny)))
      intro x
      by_cases e : g*p*x⁻¹ ∈ transpositions n
      · rw [(pair x (evenNbr hp hg e)).2,(pair g hg).1,not_not]
      · simp [N,e]
  exact (pointwise Y).mpr cov

open OMA.R_arxiv_2506_00360_R1_H1_R1 Finset

lemma differenceEven (Y Z U : Set (SymmetricGroup n)) (i j : Fin n)
    (dif : ∀ x, x ∈ U ↔ (x ∈ Y ∧ x ∉ Z) ∨ (x ∈ Z ∧ x ∉ Y))
    (hn : 5 ≤ n)
    (a : ∀ g, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1*ty.2 = g)
    (b : ∀ g, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Z ∧ ty.1*ty.2 = g) :
    Even {x : SymmetricGroup n | x ∈ U ∧ x i = j}.ncard := by
  classical
  let A := univ.filter fun x => x ∈ Y ∧ x i = j
  let B := univ.filter fun x => x ∈ Z ∧ x i = j
  have eq : A.card = B.card := by
    have h := Nat.eq_of_mul_eq_mul_left (show 0 < n*(n-1)/2+1 by omega)
      ((card_T1_mul_Y_eq_factorial a).trans (card_T1_mul_Y_eq_factorial b).symm)
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    exact (card_filter_apply_eq_of_tiles_insert_one hn a i j).trans
      (h.trans (card_filter_apply_eq_of_tiles_insert_one hn b i j).symm)
  have u : {x : SymmetricGroup n | x ∈ U ∧ x i = j} = ↑((A \ B) ∪ (B \ A)) := by
    ext x
    simp [A,B,dif]
    tauto
  have dis : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (mem_sdiff.mp g).1
  rw [u,Set.ncard_coe_finset,card_union_of_disjoint dis,card_sdiff,card_sdiff,inter_comm B A,eq]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 800000 in
theorem componentParity : H1 := by
  intro n hn p hp N E he one two R no U sub closed i j
  have sym (x y) : R x y → R y x := by
    rintro ⟨hx,hy,ne,g,hg,ge,nx,ny⟩
    exact ⟨hy,hx,ne.symm,g,hg,ge,ny,nx⟩
  obtain ⟨c,hc⟩ := (oddWalk R sym).mp no
  let d := fun x => (x ∈ U ↔ ¬ c x)
  have hd (x y) (h : R x y) : d x ↔ ¬ d y := by
    have m : x ∈ U ↔ y ∈ U := ⟨closed x y h,closed y x (sym x y h)⟩
    unfold d
    rw [m,hc _ _ h]
    tauto
  let Y := {x | (x ∈ E ∧ c x) ∨ (x*p ∈ E ∧ ¬ c (x*p))}
  let Z := {x | (x ∈ E ∧ d x) ∨ (x*p ∈ E ∧ ¬ d (x*p))}
  refine differenceEven Y Z {x | x ∈ U ∨ x*p ∈ U} i j ?_ hn
    (liftBy hp E he one two c hc) (liftBy hp E he one two d hd)
  intro x
  have a : x ∈ U → x ∈ E := fun h => sub h
  have b : x*p ∈ U → x*p ∈ E := fun h => sub h
  have dis : x ∈ E → x*p ∉ E := by
    intro m l
    have eq := he _ l
    rw [map_mul,he _ m,swapSign hp,one_mul] at eq
    contradiction
  simp only [Set.mem_ofPred_eq,Y,Z,d]
  tauto

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1.H1 := by
  rintro h1 h2 n hn en d₁ d₂ ⟨Y,tile,_⟩
  obtain ⟨p,hp,bad⟩ := h2 n hn en d₁ d₂
  obtain ⟨E,even,one,two,c,hc⟩ := project hp Y tile
  let N := fun g x : SymmetricGroup n => g*p*x⁻¹ ∈ transpositions n
  let R := fun x y => x ∈ E ∧ y ∈ E ∧ x ≠ y ∧
    ∃ g, sign g = 1 ∧ g ∉ E ∧ N g x ∧ N g y
  have sym (x y) : R x y → R y x := by
    rintro ⟨hx,hy,ne,g,hg,ge,nx,ny⟩
    exact ⟨hy,hx,ne.symm,g,hg,ge,ny,nx⟩
  have no : ¬ ∃ x y, R x y ∧ ReflTransGen (fun u v => ∃ z, R u z ∧ R z v) x y := by
    apply (oddWalk R sym).mpr
    refine ⟨c,?_⟩
    rintro x y ⟨ex,ey,ne,g,hg,ge,nx,ny⟩
    exact hc x y ex ey ne g hg ge nx ny
  exact no (bad E even one two (h1 n (by omega) p hp E even one two no))

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R2
