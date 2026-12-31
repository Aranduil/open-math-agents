import OMAStatements.S_mo_344533
import Mathlib

-- Credit: @pankajarm

namespace OMA.X108P344533
open OMA.S_mo_344533

theorem sshom_ext {K L : S_mo_344533.SSet} {a b : SSetHom K L}
    (h : ∀ n x, a.app n x = b.app n x) : a = b := by
  cases a; cases b
  congr
  funext n x
  exact h n x

theorem bishom_ext {K L : BiSSet} {a b : BiSSetHom K L}
    (h : ∀ p q x, a.app p q x = b.app p q x) : a = b := by
  cases a; cases b
  congr
  funext p q x
  exact h p q x

/-- forward direction of (1a) -/
theorem fib_to_rlp (X : BiSSet) (hX : IsBiFibrant X) : HasBiHornRLP X := by
  intro n m hn hm k l α
  let top : SSetHom (horn m l) (mapH (stdSimplex n) X) :=
    { app := fun q g =>
        { app := fun p f => α.app p q ⟨(f, g.val), Or.inr g.property⟩
          natural := fun {p₁ p₂} a f => by
            have := α.natural a (SimplexHom.id q) ⟨(f, g.val), Or.inr g.property⟩
            exact this }
      natural := fun {q₁ q₂} b g => by
        apply sshom_ext
        intro p f
        have := α.natural (SimplexHom.id p) b ⟨(f, g.val), Or.inr g.property⟩
        exact this }
  let bot : SSetHom (stdSimplex m) (mapH (horn n k) X) :=
    { app := fun q g =>
        { app := fun p f => α.app p q ⟨(f.val, g), Or.inl f.property⟩
          natural := fun {p₁ p₂} a f => by
            have := α.natural a (SimplexHom.id q) ⟨(f.val, g), Or.inl f.property⟩
            exact this }
      natural := fun {q₁ q₂} b g => by
        apply sshom_ext
        intro p f
        have := α.natural (SimplexHom.id p) b ⟨(f.val, g), Or.inl f.property⟩
        exact this }
  obtain ⟨lift, h1, h2⟩ := hX n hn k m hm l top bot (by
    intro q x
    apply sshom_ext
    intro p f
    rfl)
  refine ⟨{ app := fun p q x => (lift.app q x.2).app p x.1
            natural := fun {p₁ p₂ q₁ q₂} a b x => ?_ }, ?_⟩
  · have e1 := lift.natural b x.2
    have e2 := (lift.app q₂ x.2).natural a x.1
    show (lift.app q₁ (SimplexHom.comp x.2 b)).app p₁ (SimplexHom.comp x.1 a) = _
    have e1' : lift.app q₁ (SimplexHom.comp x.2 b) = (mapH (stdSimplex n) X).map b (lift.app q₂ x.2) := e1
    rw [e1']
    show X.map (SimplexHom.id p₁) b ((lift.app q₂ x.2).app p₁ (SimplexHom.comp x.1 a)) = _
    have e2' : (lift.app q₂ x.2).app p₁ (SimplexHom.comp x.1 a) =
        X.map a (SimplexHom.id q₂) ((lift.app q₂ x.2).app p₂ x.1) := e2
    rw [e2']
    exact (X.map_comp a (SimplexHom.id p₁) (SimplexHom.id q₂) b _).symm
  · intro p q x
    rcases x with ⟨⟨f, g⟩, hx | hx⟩
    · have := congrArg (fun s : SSetHom (horn n k) (horizSlice X q) => s.app p ⟨f, hx⟩) (h2 q g)
      exact this
    · have := congrArg (fun s : SSetHom (stdSimplex n) (horizSlice X q) => s.app p f) (h1 q ⟨g, hx⟩)
      exact this

open Classical in
noncomputable def afun {X : BiSSet} {n m : Nat} {k : Fin (n + 1)} {l : Fin (m + 1)}
    (top : SSetHom (horn m l) (mapH (stdSimplex n) X))
    (bot : SSetHom (stdSimplex m) (mapH (horn n k) X)) (p q : Nat)
    (f : SimplexHom p n) (g : SimplexHom q m)
    (hx : (∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (p + 1), f.toFun i ≠ j) ∨
      (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), g.toFun i ≠ j)) : X.obj p q :=
  if hg : (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), g.toFun i ≠ j) then
    (top.app q (⟨g, hg⟩ : (horn m l).obj q)).app p f
  else (bot.app q g).app p (⟨f, hx.resolve_right hg⟩ : (horn n k).obj p)

theorem afun_pos {X : BiSSet} {n m : Nat} {k : Fin (n + 1)} {l : Fin (m + 1)}
    (top : SSetHom (horn m l) (mapH (stdSimplex n) X))
    (bot : SSetHom (stdSimplex m) (mapH (horn n k) X)) (p q : Nat)
    (f : SimplexHom p n) (g : SimplexHom q m) hx
    (hg : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), g.toFun i ≠ j) :
    afun top bot p q f g hx = (top.app q (⟨g, hg⟩ : (horn m l).obj q)).app p f :=
  dif_pos hg

theorem afun_hf {X : BiSSet} {n m : Nat} {k : Fin (n + 1)} {l : Fin (m + 1)}
    (top : SSetHom (horn m l) (mapH (stdSimplex n) X))
    (bot : SSetHom (stdSimplex m) (mapH (horn n k) X))
    (hc' : ∀ q (g : (horn m l).obj q) p (f : (horn n k).obj p),
      (top.app q g).app p f.val = (bot.app q g.val).app p f) (p q : Nat)
    (f : SimplexHom p n) (g : SimplexHom q m) hx
    (hf : ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (p + 1), f.toFun i ≠ j) :
    afun top bot p q f g hx = (bot.app q g).app p (⟨f, hf⟩ : (horn n k).obj p) := by
  by_cases h : (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), g.toFun i ≠ j)
  · exact (dif_pos h).trans (hc' q ⟨g, h⟩ p ⟨f, hf⟩)
  · exact dif_neg h

/-- backward direction of (1a) -/
theorem rlp_to_fib (X : BiSSet) (hX : HasBiHornRLP X) : IsBiFibrant X := by
  intro n hn k m hm l top bot hc
  have hc' : ∀ q (g : (horn m l).obj q) p (f : (horn n k).obj p),
      (top.app q g).app p f.val = (bot.app q g.val).app p f := by
    intro q g p f
    exact congrArg (fun s : SSetHom (horn n k) (horizSlice X q) => s.app p f) (hc q g)
  let α : BiSSetHom (biHorn n m k l) X :=
    { app := fun p q x => afun top bot p q x.val.1 x.val.2 x.property
      natural := fun {p₁ p₂ q₁ q₂} a b x => by
        rcases x with ⟨⟨f, g⟩, hx⟩
        show afun top bot p₁ q₁ (SimplexHom.comp f a) (SimplexHom.comp g b) _ =
          X.map a b (afun top bot p₂ q₂ f g hx)
        by_cases hg : (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q₂ + 1), g.toFun i ≠ j)
        · have hg' : (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q₁ + 1),
              (SimplexHom.comp g b).toFun i ≠ j) := by
            obtain ⟨j, hj, hi⟩ := hg
            exact ⟨j, hj, fun i => hi (b.toFun i)⟩
          refine (afun_pos top bot p₁ q₁ _ _ _ hg').trans ?_
          refine Eq.trans ?_ (congrArg (X.map a b) (afun_pos top bot p₂ q₂ f g hx hg).symm)
          have e1 : top.app q₁ ⟨SimplexHom.comp g b, hg'⟩ =
              (mapH (stdSimplex n) X).map b (top.app q₂ ⟨g, hg⟩) := top.natural b ⟨g, hg⟩
          rw [e1]
          show X.map (SimplexHom.id p₁) b ((top.app q₂ ⟨g, hg⟩).app p₁ (SimplexHom.comp f a)) = _
          have e2 : (top.app q₂ ⟨g, hg⟩).app p₁ (SimplexHom.comp f a) =
              X.map a (SimplexHom.id q₂) ((top.app q₂ ⟨g, hg⟩).app p₂ f) :=
            (top.app q₂ ⟨g, hg⟩).natural a f
          rw [e2]
          exact (X.map_comp a (SimplexHom.id p₁) (SimplexHom.id q₂) b _).symm
        · have hf := hx.resolve_right hg
          have hf' : (∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (p₁ + 1),
              (SimplexHom.comp f a).toFun i ≠ j) := by
            obtain ⟨j, hj, hi⟩ := hf
            exact ⟨j, hj, fun i => hi (a.toFun i)⟩
          refine (afun_hf top bot hc' p₁ q₁ _ _ _ hf').trans ?_
          refine Eq.trans ?_ (congrArg (X.map a b) (afun_hf top bot hc' p₂ q₂ f g hx hf).symm)
          have e1 : bot.app q₁ (SimplexHom.comp g b) =
              (mapH (horn n k) X).map b (bot.app q₂ g) := bot.natural b g
          rw [e1]
          show X.map (SimplexHom.id p₁) b ((bot.app q₂ g).app p₁ ⟨SimplexHom.comp f a, hf'⟩) = _
          have e2 : (bot.app q₂ g).app p₁ ((horn n k).map a ⟨f, hf⟩) =
              X.map a (SimplexHom.id q₂) ((bot.app q₂ g).app p₂ ⟨f, hf⟩) :=
            (bot.app q₂ g).natural a ⟨f, hf⟩
          have e3 : (horn n k).map a ⟨f, hf⟩ = ⟨SimplexHom.comp f a, hf'⟩ := rfl
          rw [e3] at e2
          rw [e2]
          exact (X.map_comp a (SimplexHom.id p₁) (SimplexHom.id q₂) b _).symm }
  obtain ⟨β, hβ⟩ := hX n m hn hm k l α
  refine ⟨{ app := fun q g =>
              { app := fun p f => β.app p q (f, g)
                natural := fun {p₁ p₂} a f => by
                  have := β.natural a (SimplexHom.id q) (f, g)
                  exact this }
            natural := fun {q₁ q₂} b g => by
              apply sshom_ext
              intro p f
              have := β.natural (SimplexHom.id p) b (f, g)
              exact this }, ?_, ?_⟩
  · intro q g
    apply sshom_ext
    intro p f
    have := hβ p q ⟨(f, g.val), Or.inr g.property⟩
    show β.app p q (f, g.val) = _
    refine this.trans ?_
    exact afun_pos top bot p q f g.val (Or.inr g.property) g.property
  · intro q g
    apply sshom_ext
    intro p f
    have := hβ p q ⟨(f.val, g), Or.inl f.property⟩
    show β.app p q (f.val, g) = _
    refine this.trans ?_
    exact afun_hf top bot hc' p q f.val g (Or.inl f.property) f.property

theorem rlp_transpose (X : BiSSet) (hX : HasBiHornRLP X) :
    HasBiHornRLP (transposeBiSSet X) := by
  intro n m hn hm k l α
  let α' : BiSSetHom (biHorn m n l k) X :=
    { app := fun p q x => α.app q p ⟨(x.val.2, x.val.1), x.property.symm⟩
      natural := fun {p₁ p₂ q₁ q₂} a b x => α.natural b a ⟨(x.val.2, x.val.1), x.property.symm⟩ }
  obtain ⟨β', hβ'⟩ := hX m n hm hn l k α'
  exact ⟨{ app := fun p q x => β'.app q p (x.2, x.1)
           natural := fun {p₁ p₂ q₁ q₂} a b x => β'.natural b a (x.2, x.1) },
    fun p q x => hβ' q p ⟨(x.val.2, x.val.1), x.property.symm⟩⟩

theorem clause1a (X : BiSSet) : IsBiFibrant X ↔ HasBiHornRLP X :=
  ⟨fib_to_rlp X, rlp_to_fib X⟩

theorem clause1b (X : BiSSet) : IsBiFibrant X ↔ IsBiFibrant (transposeBiSSet X) := by
  rw [clause1a, clause1a]
  exact ⟨rlp_transpose X, fun h => rlp_transpose (transposeBiSSet X) h⟩

end OMA.X108P344533

namespace OMA.X108P344533
open OMA.S_mo_344533

def vtx {q : Nat} (i : Fin (q + 1)) : SimplexHom 0 q := ⟨fun _ => i, fun _ _ _ => le_refl _⟩

def cst {q m : Nat} (v : Fin (m + 1)) : SimplexHom q m := ⟨fun _ => v, fun _ _ _ => le_refl _⟩

theorem shom_ext {m n : Nat} {a b : SimplexHom m n} (h : ∀ i, a.toFun i = b.toFun i) :
    a = b := by
  cases a; cases b
  congr
  funext i
  exact h i

def edge {m : Nat} (a b : Fin (m + 1)) (hab : a.val ≤ b.val) : SimplexHom 1 m :=
  ⟨fun i => if i.val = 0 then a else b, by
    intro i j hij
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · simp [hi, hj]
      · simp [hi, hj, hab]
    · have hj : j.val ≠ 0 := by omega
      simp [hi, hj]⟩

theorem other_ne {m : Nat} (hm : 1 ≤ m) (l : Fin (m + 1)) :
    ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1, (cst l : SimplexHom 0 m).toFun i ≠ j := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), j.val ≠ l.val := by
    by_cases hl : l.val = 0
    · exact ⟨⟨1, by omega⟩, by simp only; omega⟩
    · exact ⟨⟨0, by omega⟩, by simp only; omega⟩
  exact ⟨j, fun h => hj (h ▸ rfl), fun _ h => hj (h ▸ rfl)⟩

theorem glue_nat (K : S_mo_344533.SSet) (glue : ∀ q, (Fin (q + 1) → K.obj 0) → K.obj q)
    (h1 : ∀ q v (i : Fin (q + 1)), K.map (vtx i) (glue q v) = v i)
    (h2 : ∀ q (x : K.obj q), x = glue q (fun i => K.map (vtx i) x))
    {q q' : Nat} (f : SimplexHom q' q) (v : Fin (q + 1) → K.obj 0) :
    K.map f (glue q v) = glue q' (fun i => v (f.toFun i)) := by
  rw [h2 q' (K.map f (glue q v))]
  congr 1
  funext i
  rw [← K.map_comp]
  exact h1 q v (f.toFun i)

theorem kan_of_glue (K : S_mo_344533.SSet) (glue : ∀ q, (Fin (q + 1) → K.obj 0) → K.obj q)
    (h1 : ∀ q v (i : Fin (q + 1)), K.map (vtx i) (glue q v) = v i)
    (h2 : ∀ q (x : K.obj q), x = glue q (fun i => K.map (vtx i) x)) : IsKanComplex K := by
  classical
  intro m hm l top
  let w : Fin (m + 1) → K.obj 0 := fun v =>
    if h : (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1, (cst v : SimplexHom 0 m).toFun i ≠ j) then
      top.app 0 ⟨cst v, h⟩
    else top.app 0 ⟨cst l, other_ne hm l⟩
  refine ⟨{ app := fun q g => glue q (fun i => w (g.toFun i))
            natural := fun {q₁ q₂} f g => ?_ }, ?_⟩
  · exact (glue_nat K glue h1 h2 f (fun i => w (g.toFun i))).symm
  · intro q y
    show glue q (fun i => w (y.val.toFun i)) = _
    rw [h2 q (top.app q y)]
    congr 1
    funext i
    have hy : (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i' : Fin 1,
        (cst (y.val.toFun i) : SimplexHom 0 m).toFun i' ≠ j) := by
      obtain ⟨j, hj, hi⟩ := y.property
      exact ⟨j, hj, fun _ => hi i⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos hy, ← top.natural]
    rfl

end OMA.X108P344533

namespace OMA.X108P344533
open OMA.S_mo_344533

theorem fin1_eq (a : Fin (0 + 1)) : a = 0 := Fin.ext (by have := a.isLt; simp only [Fin.val_zero]; omega)

theorem chaotic_horiz_kan (q : Nat) : IsKanComplex (horizSlice chaoticBiSimplex q) :=
  kan_of_glue _ (fun _ v => fun i => v i 0)
    (by
      intro p v i
      funext a j
      obtain rfl := fin1_eq a
      rfl)
    (by intro p x; rfl)

theorem chaotic_vert_kan (p : Nat) : IsKanComplex (vertSlice chaoticBiSimplex p) :=
  kan_of_glue _ (fun _ v => fun i j => v j i 0)
    (by
      intro q v j
      funext i a
      obtain rfl := fin1_eq a
      rfl)
    (by intro q x; rfl)

theorem chaotic_levelwise : IsBiLevelwiseKan chaoticBiSimplex :=
  ⟨chaotic_horiz_kan, chaotic_vert_kan⟩

theorem hE_vert_kan (p : Nat) : IsKanComplex (vertSlice (horizConst chaoticSimplex) p) :=
  kan_of_glue _ (fun _ v => fun i => v i 0)
    (by
      intro q v i
      funext a
      obtain rfl := fin1_eq a
      rfl)
    (by intro q x; rfl)

end OMA.X108P344533

namespace OMA.X108P344533
open OMA.S_mo_344533

theorem edge_ne {n : Nat} (a b j : Fin (n + 1)) (hab : a.val ≤ b.val) (ha : a ≠ j) (hb : b ≠ j) :
    ∀ i, (edge a b hab).toFun i ≠ j := by
  intro i
  show (if _ then _ else _) ≠ j
  split
  · exact ha
  · exact hb

theorem chaotic_rlp : HasBiHornRLP chaoticBiSimplex := by
  classical
  intro n m hn hm k l α
  let V : Fin (n + 1) → Fin (m + 1) → Bool := fun a b =>
    if h : ((∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin 1, (cst a : SimplexHom 0 n).toFun i ≠ j) ∨
      (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1, (cst b : SimplexHom 0 m).toFun i ≠ j)) then
      α.app 0 0 ⟨(cst a, cst b), h⟩ 0 0
    else false
  refine ⟨{ app := fun p q x => fun i j => V (x.1.toFun i) (x.2.toFun j)
            natural := fun _ _ _ => rfl }, ?_⟩
  intro p q x
  funext i j
  have e := α.natural (vtx i) (vtx j) x
  have e2 : α.app p q x i j = α.app 0 0 ((biHorn n m k l).map (vtx i) (vtx j) x) 0 0 := by
    rw [e]; rfl
  rw [e2]
  have hx : ((∃ j' : Fin (n + 1), j' ≠ k ∧ ∀ i' : Fin 1,
        (cst (x.val.1.toFun i) : SimplexHom 0 n).toFun i' ≠ j') ∨
      (∃ j' : Fin (m + 1), j' ≠ l ∧ ∀ i' : Fin 1,
        (cst (x.val.2.toFun j) : SimplexHom 0 m).toFun i' ≠ j')) := by
    rcases x.property with ⟨j', h1, h2⟩ | ⟨j', h1, h2⟩
    · exact Or.inl ⟨j', h1, fun _ => h2 i⟩
    · exact Or.inr ⟨j', h1, fun _ => h2 j⟩
  show (if h : _ then _ else _) = _
  exact dif_pos hx

theorem chaotic_bifib : IsBiFibrant chaoticBiSimplex :=
  (clause1a _).2 chaotic_rlp

theorem horizConst_rlp (K : S_mo_344533.SSet) : HasBiHornRLP (horizConst K) := by
  intro n m hn hm k l α
  have hk : ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin 1, (cst k : SimplexHom 0 n).toFun i ≠ j :=
    other_ne hn k
  refine ⟨{ app := fun p q x => α.app 0 q ⟨(cst k, x.2), Or.inl hk⟩
            natural := fun {p₁ p₂ q₁ q₂} a b x => ?_ }, ?_⟩
  · have := α.natural (SimplexHom.id 0) b ⟨(cst k, x.2), Or.inl hk⟩
    exact this
  · intro p q x
    -- reduce x to a vertex in the horizontal direction
    have hred : ∀ {p' : Nat} (a : SimplexHom 0 p') (y : (biHorn n m k l).obj p' q),
        α.app 0 q ((biHorn n m k l).map a (SimplexHom.id q) y) = α.app p' q y := by
      intro p' a y
      rw [α.natural]
      exact K.map_id q _
    show α.app 0 q ⟨(cst k, x.val.2), Or.inl hk⟩ = α.app p q x
    rw [← hred (vtx 0) x]
    -- now compare vertex x.1 0 with k through an edge
    have key : ∀ (c : Fin (n + 1)) (hc : ((∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin 1,
          (cst c : SimplexHom 0 n).toFun i ≠ j) ∨
        (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), x.val.2.toFun i ≠ j))),
        α.app 0 q ⟨(cst k, x.val.2), Or.inl hk⟩ = α.app 0 q ⟨(cst c, x.val.2), hc⟩ := by
      intro c hc
      by_cases hck : c = k
      · subst hck; rfl
      · -- edge between c and k
        have hedge : ∀ (a b : Fin (n + 1)) (hab : a.val ≤ b.val),
            ((∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (1 + 1), (edge a b hab).toFun i ≠ j) ∨
              (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), x.val.2.toFun i ≠ j)) →
            ∀ ha hb, α.app 0 q ⟨(cst a, x.val.2), ha⟩ = α.app 0 q ⟨(cst b, x.val.2), hb⟩ := by
          intro a b hab he ha hb
          have e0 := hred (vtx 0) ⟨(edge a b hab, x.val.2), he⟩
          have e1 := hred (vtx 1) ⟨(edge a b hab, x.val.2), he⟩
          have q0 : ((biHorn n m k l).map (vtx 0) (SimplexHom.id q)
              ⟨(edge a b hab, x.val.2), he⟩) = ⟨(cst a, x.val.2), ha⟩ := by
            apply Subtype.ext
            apply Prod.ext
            · apply shom_ext; intro i; rfl
            · rfl
          have q1 : ((biHorn n m k l).map (vtx 1) (SimplexHom.id q)
              ⟨(edge a b hab, x.val.2), he⟩) = ⟨(cst b, x.val.2), hb⟩ := by
            apply Subtype.ext
            apply Prod.ext
            · apply shom_ext; intro i; rfl
            · rfl
          rw [q0] at e0
          rw [q1] at e1
          rw [e0, e1]
        have hmem : ∀ (a b : Fin (n + 1)) (hab : a.val ≤ b.val), (a = c ∨ a = k) → (b = c ∨ b = k) →
            ((∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (1 + 1), (edge a b hab).toFun i ≠ j) ∨
              (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), x.val.2.toFun i ≠ j)) := by
          intro a b hab ha hb
          rcases hc with ⟨j, hj, hjc⟩ | h
          · left
            have hjc' : c ≠ j := hjc 0
            refine ⟨j, hj, edge_ne _ _ _ _ ?_ ?_⟩
            · rcases ha with rfl | rfl
              · exact hjc'
              · exact fun h => hj h.symm
            · rcases hb with rfl | rfl
              · exact hjc'
              · exact fun h => hj h.symm
          · exact Or.inr h
        by_cases hlt : c.val ≤ k.val
        · exact (hedge c k hlt (hmem c k hlt (Or.inl rfl) (Or.inr rfl)) hc (Or.inl hk)).symm
        · have hle : k.val ≤ c.val := by omega
          exact hedge k c hle (hmem k c hle (Or.inr rfl) (Or.inl rfl)) (Or.inl hk) hc
    exact key (x.val.1.toFun 0) _

theorem horizConst_bifib (K : S_mo_344533.SSet) : IsBiFibrant (horizConst K) :=
  (clause1a _).2 (horizConst_rlp K)

end OMA.X108P344533

namespace OMA.X108P344533
open OMA.S_mo_344533

def bit (a : Fin 2) : Bool := decide (a.val = 1)

def axesAlpha : BiSSetHom (biHorn 1 1 0 0) axesUnion where
  app p q x := ⟨(fun i => bit (x.val.1.toFun i), fun j => bit (x.val.2.toFun j)), by
    rcases x.property with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
    · left
      intro i
      have hj1 : j.val = 1 := by
        have := j.isLt
        have : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
        omega
      have := h i
      have hv : (x.val.1.toFun i).val ≠ 1 := fun h1 => this (Fin.ext (h1.trans hj1.symm))
      simp only [bit, hv, decide_false]
    · right
      intro i
      have hj1 : j.val = 1 := by
        have := j.isLt
        have : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
        omega
      have := h i
      have hv : (x.val.2.toFun i).val ≠ 1 := fun h1 => this (Fin.ext (h1.trans hj1.symm))
      simp only [bit, hv, decide_false]⟩
  natural _ _ _ := rfl

theorem axes_not_rlp : ¬ HasBiHornRLP axesUnion := by
  intro h
  obtain ⟨β, hβ⟩ := h 1 1 le_rfl le_rfl 0 0 axesAlpha
  have m1 : ∃ j : Fin (1 + 1), j ≠ 0 ∧ ∀ i : Fin (1 + 1), (cst 0 : SimplexHom 1 1).toFun i ≠ j :=
    ⟨1, by decide, fun _ h => absurd (congrArg Fin.val h) (show (0 : Nat) ≠ 1 by decide)⟩
  have e1 := hβ 1 1 ⟨(SimplexHom.id 1, cst 0), Or.inr m1⟩
  have n1 := β.natural (SimplexHom.id 1) (cst 0 : SimplexHom 1 1) (SimplexHom.id 1, SimplexHom.id 1)
  have e2 := hβ 1 1 ⟨(cst 0, SimplexHom.id 1), Or.inl m1⟩
  have n2 := β.natural (cst 0 : SimplexHom 1 1) (SimplexHom.id 1) (SimplexHom.id 1, SimplexHom.id 1)
  have hF : (β.app 1 1 (SimplexHom.id 1, SimplexHom.id 1)).val.1 1 = true := by
    have := congrArg (fun z => z.val.1 1) (n1.symm.trans e1)
    exact this
  have hG : (β.app 1 1 (SimplexHom.id 1, SimplexHom.id 1)).val.2 1 = true := by
    have := congrArg (fun z => z.val.2 1) (n2.symm.trans e2)
    exact this
  rcases (β.app 1 1 (SimplexHom.id 1, SimplexHom.id 1)).property with h1 | h2
  · rw [h1 1] at hF; exact Bool.false_ne_true hF
  · rw [h2 1] at hG; exact Bool.false_ne_true hG

theorem axes_not_bifib : ¬ IsBiFibrant axesUnion := fun h => axes_not_rlp ((clause1a _).1 h)

end OMA.X108P344533

namespace OMA.X108P344533
open OMA.S_mo_344533

def topD : SSetHom (horn 2 0) (vertSlice (horizConst (S_mo_344533.stdSimplex 1)) 0) where
  app q f := ⟨fun i => if (f.val.toFun i).val = 1 then 1 else 0, by
    intro i j hij
    have hm := f.val.mono i j hij
    obtain ⟨j', hj', hf⟩ := f.property
    have hj'v : j'.val = 1 ∨ j'.val = 2 := by
      have := j'.isLt
      have : j'.val ≠ 0 := fun h0 => hj' (Fin.ext h0)
      omega
    have hfi := hf i
    have hfj := hf j
    have hfi' : (f.val.toFun i).val ≠ j'.val := fun h => hfi (Fin.ext h)
    have hfj' : (f.val.toFun j).val ≠ j'.val := fun h => hfj (Fin.ext h)
    have := (f.val.toFun j).isLt
    by_cases h1 : (f.val.toFun i).val = 1
    · by_cases h2 : (f.val.toFun j).val = 1
      · simp [h1, h2]
      · exfalso; omega
    · by_cases h2 : (f.val.toFun j).val = 1
      · simp [h1, h2]
      · simp [h1, h2]⟩
  natural _ _ := rfl

theorem d1_not_kan : ¬ IsKanComplex (vertSlice (horizConst (S_mo_344533.stdSimplex 1)) 0) := by
  intro h
  obtain ⟨L, hL⟩ := h 2 (by decide) 0 topD
  have m1 : ∃ j : Fin (2 + 1), j ≠ 0 ∧ ∀ i : Fin (0 + 1), (cst 1 : SimplexHom 0 2).toFun i ≠ j :=
    ⟨2, by decide, fun _ h => absurd (congrArg Fin.val h) (show (1 : Nat) ≠ 2 by decide)⟩
  have m2 : ∃ j : Fin (2 + 1), j ≠ 0 ∧ ∀ i : Fin (0 + 1), (cst 2 : SimplexHom 0 2).toFun i ≠ j :=
    ⟨1, by decide, fun _ h => absurd (congrArg Fin.val h) (show (2 : Nat) ≠ 1 by decide)⟩
  have h1 := hL 0 ⟨cst 1, m1⟩
  have h2 := hL 0 ⟨cst 2, m2⟩
  have n1 := L.natural (vtx 1) (SimplexHom.id 2)
  have n2 := L.natural (vtx 2) (SimplexHom.id 2)
  have a1 : ((L.app 2 (SimplexHom.id 2)).toFun 1).val = 1 := by
    have := congrArg (fun s : SimplexHom 0 1 => (s.toFun 0).val) (n1.symm.trans h1)
    refine this.trans ?_
    simp [topD, cst]
  have a2 : ((L.app 2 (SimplexHom.id 2)).toFun 2).val = 0 := by
    have := congrArg (fun s : SimplexHom 0 1 => (s.toFun 0).val) (n2.symm.trans h2)
    refine this.trans ?_
    simp [topD, cst]
  have := (L.app 2 (SimplexHom.id 2)).mono 1 2 (by decide)
  omega

end OMA.X108P344533

namespace OMA.X108P344533
open OMA.S_mo_344533

theorem bdry0_empty {p : Nat} (f : (bdrySimplex 0).obj p) : False := by
  obtain ⟨j, hj⟩ := f.property
  apply hj 0
  apply Fin.ext
  have h1 := (f.val.toFun 0).isLt
  have h2 := j.isLt
  omega

theorem reedy_vert0 (X : BiSSet) (hX : IsReedyFibrant X) : IsKanComplex (vertSlice X 0) := by
  intro m hm l top
  let top' : SSetHom (horn m l) (mapH (S_mo_344533.stdSimplex 0) X) :=
    { app := fun q g =>
        { app := fun p f => X.map f (SimplexHom.id q) (top.app q g)
          natural := fun {p₁ p₂} a f => by
            exact X.map_comp (f : SimplexHom p₂ 0) a (SimplexHom.id q) (SimplexHom.id q) _ }
      natural := fun {q₁ q₂} b g => by
        apply sshom_ext
        intro p f
        show X.map f (SimplexHom.id q₁) (top.app q₁ ((horn m l).map b g)) =
          X.map (SimplexHom.id p) b (X.map f (SimplexHom.id q₂) (top.app q₂ g))
        rw [top.natural]
        show X.map f (SimplexHom.id q₁) (X.map (SimplexHom.id 0) b (top.app q₂ g)) = _
        exact (X.map_comp (SimplexHom.id 0) (f : SimplexHom p 0) b (SimplexHom.id q₁) _).symm.trans
          (X.map_comp (f : SimplexHom p 0) (SimplexHom.id p) (SimplexHom.id q₂) b _) }
  let bot : SSetHom (S_mo_344533.stdSimplex m) (mapH (bdrySimplex 0) X) :=
    { app := fun q g =>
        { app := fun p f => (bdry0_empty f).elim
          natural := fun _ f => (bdry0_empty f).elim }
      natural := fun _ _ => sshom_ext (fun _ f => (bdry0_empty f).elim) }
  obtain ⟨L, hL1, _⟩ := hX 0 m hm l top' bot (fun _ _ => sshom_ext (fun _ f => (bdry0_empty f).elim))
  refine ⟨{ app := fun q g => (L.app q g).app 0 (SimplexHom.id 0)
            natural := fun {q₁ q₂} b g => by
              have := congrArg (fun s : SSetHom (S_mo_344533.stdSimplex 0) (horizSlice X q₁) =>
                s.app 0 (SimplexHom.id 0)) (L.natural b g)
              exact this }, ?_⟩
  intro q y
  have := congrArg (fun s : SSetHom (S_mo_344533.stdSimplex 0) (horizSlice X q) =>
    s.app 0 (SimplexHom.id 0)) (hL1 q y)
  refine this.trans ?_
  exact X.map_id 0 q _

theorem hD1_not_levelwise : ¬ IsBiLevelwiseKan (horizConst (S_mo_344533.stdSimplex 1)) :=
  fun h => d1_not_kan (h.2 0)

theorem hD1_not_reedy : ¬ IsReedyFibrant (horizConst (S_mo_344533.stdSimplex 1)) :=
  fun h => d1_not_kan (reedy_vert0 _ h)

end OMA.X108P344533

namespace OMA.X108P344533
open OMA.S_mo_344533

theorem const_horiz_kan (K : S_mo_344533.SSet) (q : Nat) : IsKanComplex (horizSlice (horizConst K) q) := by
  intro m hm l top
  have hl := other_ne hm l
  have hred : ∀ {p' : Nat} (a : SimplexHom 0 p') (y : (horn m l).obj p'),
      top.app 0 ((horn m l).map a y) = top.app p' y := by
    intro p' a y
    rw [top.natural]
    exact K.map_id q _
  have hedge : ∀ (a b : Fin (m + 1)) (hab : a.val ≤ b.val),
      (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (1 + 1), (edge a b hab).toFun i ≠ j) →
      ∀ ha hb, top.app 0 ⟨cst a, ha⟩ = top.app 0 ⟨cst b, hb⟩ := by
    intro a b hab he ha hb
    have e0 := hred (vtx 0) ⟨edge a b hab, he⟩
    have e1 := hred (vtx 1) ⟨edge a b hab, he⟩
    have q0 : (horn m l).map (vtx 0) ⟨edge a b hab, he⟩ = ⟨cst a, ha⟩ := by
      apply Subtype.ext; apply shom_ext; intro i; rfl
    have q1 : (horn m l).map (vtx 1) ⟨edge a b hab, he⟩ = ⟨cst b, hb⟩ := by
      apply Subtype.ext; apply shom_ext; intro i; rfl
    rw [q0] at e0
    rw [q1] at e1
    rw [e0, e1]
  have key : ∀ (c : Fin (m + 1)) hc, top.app 0 ⟨cst c, hc⟩ = top.app 0 ⟨cst l, hl⟩ := by
    intro c hc
    by_cases hcl : c = l
    · subst hcl; rfl
    · obtain ⟨j, hj, hjc⟩ := hc
      have hjc' : c ≠ j := hjc 0
      by_cases hlt : c.val ≤ l.val
      · exact hedge c l hlt ⟨j, hj, edge_ne _ _ _ _ hjc' (fun h => hj h.symm)⟩ _ _
      · have hle : l.val ≤ c.val := by omega
        exact (hedge l c hle ⟨j, hj, edge_ne _ _ _ _ (fun h => hj h.symm) hjc'⟩ _ _).symm
  refine ⟨{ app := fun p _ => top.app 0 ⟨cst l, hl⟩
            natural := fun _ _ => (K.map_id q _).symm }, ?_⟩
  intro p y
  show top.app 0 ⟨cst l, hl⟩ = top.app p y
  rw [← hred (vtx 0) y]
  have hy : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1, (cst (y.val.toFun 0) : SimplexHom 0 m).toFun i ≠ j := by
    obtain ⟨j, hj, h⟩ := y.property
    exact ⟨j, hj, fun _ => h 0⟩
  exact (key (y.val.toFun 0) hy).symm

theorem hE_levelwise : IsBiLevelwiseKan (horizConst chaoticSimplex) :=
  ⟨const_horiz_kan chaoticSimplex, hE_vert_kan⟩

end OMA.X108P344533

namespace OMA.X108P344533
open OMA.S_mo_344533

theorem bdry1_const {p : Nat} (f : (bdrySimplex 1).obj p) (i : Fin (p + 1)) :
    f.val.toFun i = f.val.toFun 0 := by
  obtain ⟨j, hj⟩ := f.property
  have a := hj i
  have b := hj 0
  have a' : (f.val.toFun i).val ≠ j.val := fun h => a (Fin.ext h)
  have b' : (f.val.toFun 0).val ≠ j.val := fun h => b (Fin.ext h)
  have := (f.val.toFun i).isLt
  have := (f.val.toFun 0).isLt
  have := j.isLt
  apply Fin.ext
  omega

def botE : SSetHom (S_mo_344533.stdSimplex 1) (mapH (bdrySimplex 1) (horizConst chaoticSimplex)) where
  app q g :=
    { app := fun p f => fun j => decide ((f.val.toFun 0).val = 1 ∧ (g.toFun j).val = 1)
      natural := fun {p₁ p₂} a f => by
        funext j
        exact congrArg (fun v : Fin 2 => decide (v.val = 1 ∧ (g.toFun j).val = 1))
          (bdry1_const f (a.toFun 0)) }
  natural _ _ := rfl

def topE : SSetHom (horn 1 0) (mapH (S_mo_344533.stdSimplex 1) (horizConst chaoticSimplex)) where
  app q g :=
    { app := fun _ _ => fun _ => false
      natural := fun _ _ => rfl }
  natural _ _ := rfl

theorem hE_not_reedy : ¬ IsReedyFibrant (horizConst chaoticSimplex) := by
  intro h
  obtain ⟨L, _, hL2⟩ := h 1 1 le_rfl 0 topE botE (by
    intro q y
    apply sshom_ext
    intro p f
    funext j
    show false = decide ((f.val.toFun 0).val = 1 ∧ (y.val.toFun j).val = 1)
    obtain ⟨j', hj', hy⟩ := y.property
    have hj1 : j'.val = 1 := by
      have := j'.isLt
      have : j'.val ≠ 0 := fun h0 => hj' (Fin.ext h0)
      omega
    have : (y.val.toFun j).val ≠ 1 := fun h1 => hy j (Fin.ext (h1.trans hj1.symm))
    simp [this])
  have m0 : ∃ j : Fin (1 + 1), ∀ i : Fin (0 + 1), (cst 0 : SimplexHom 0 1).toFun i ≠ j :=
    ⟨1, fun _ h => absurd (congrArg Fin.val h) (show (0 : Nat) ≠ 1 by decide)⟩
  have m1 : ∃ j : Fin (1 + 1), ∀ i : Fin (0 + 1), (cst 1 : SimplexHom 0 1).toFun i ≠ j :=
    ⟨0, fun _ h => absurd (congrArg Fin.val h) (show (1 : Nat) ≠ 0 by decide)⟩
  have e0 := congrArg (fun s : SSetHom (bdrySimplex 1) (horizSlice (horizConst chaoticSimplex) 1) =>
    s.app 0 ⟨cst 0, m0⟩ 1) (hL2 1 (SimplexHom.id 1))
  have e1 := congrArg (fun s : SSetHom (bdrySimplex 1) (horizSlice (horizConst chaoticSimplex) 1) =>
    s.app 0 ⟨cst 1, m1⟩ 1) (hL2 1 (SimplexHom.id 1))
  have c0 := (L.app 1 (SimplexHom.id 1)).natural (vtx 0) (SimplexHom.id 1)
  have c1 := (L.app 1 (SimplexHom.id 1)).natural (vtx 1) (SimplexHom.id 1)
  have z0 : (L.app 1 (SimplexHom.id 1)).app 0 (cst 0) 1 = false := by
    refine e0.trans ?_
    simp [botE, cst]
  have z1 : (L.app 1 (SimplexHom.id 1)).app 0 (cst 1) 1 = true := by
    refine e1.trans ?_
    simp [botE, cst]
    rfl
  have w0 : (L.app 1 (SimplexHom.id 1)).app 0 (cst 0) = (L.app 1 (SimplexHom.id 1)).app 1 (SimplexHom.id 1) := c0
  have w1 : (L.app 1 (SimplexHom.id 1)).app 0 (cst 1) = (L.app 1 (SimplexHom.id 1)).app 1 (SimplexHom.id 1) := c1
  rw [w0] at z0
  rw [w1] at z1
  rw [z0] at z1
  exact Bool.false_ne_true z1

end OMA.X108P344533

namespace OMA.X108P344533
open OMA.S_mo_344533

theorem chaotic_eval {K L : S_mo_344533.SSet} (φ : SSetHom K (mapH L chaoticBiSimplex)) (q : Nat)
    (y : K.obj q) (p : Nat) (f : L.obj p) (i : Fin (p + 1)) (j : Fin (q + 1)) :
    (φ.app q y).app p f i j = (φ.app 0 (K.map (vtx j) y)).app 0 (L.map (vtx i) f) 0 0 := by
  have h1 := congrArg (fun s : SSetHom L (horizSlice chaoticBiSimplex 0) =>
    s.app 0 (L.map (vtx i) f) 0 0) (φ.natural (vtx j) y)
  have h2 := congrArg (fun s : Fin (0 + 1) → Fin (q + 1) → Bool => s 0 j)
    ((φ.app q y).natural (vtx i) f)
  exact (h1.trans h2).symm

theorem chaotic_reedy : IsReedyFibrant chaoticBiSimplex := by
  classical
  intro n m hm l top bot hc
  let V : Fin (n + 1) → Fin (m + 1) → Bool := fun a b =>
    if hb : (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1, (cst b : SimplexHom 0 m).toFun i ≠ j) then
      (top.app 0 ⟨cst b, hb⟩).app 0 (cst a) 0 0
    else if ha : (∃ j : Fin (n + 1), ∀ i : Fin 1, (cst a : SimplexHom 0 n).toFun i ≠ j) then
      (bot.app 0 (cst b)).app 0 ⟨cst a, ha⟩ 0 0
    else false
  let lift : SSetHom (S_mo_344533.stdSimplex m) (mapH (S_mo_344533.stdSimplex n) chaoticBiSimplex) :=
    { app := fun q g =>
        { app := fun p f => fun i j => V (f.toFun i) (g.toFun j)
          natural := fun _ _ => rfl }
      natural := fun _ _ => rfl }
  refine ⟨lift, ?_, ?_⟩
  · intro q y
    apply sshom_ext
    intro p f
    funext i j
    show V (f.toFun i) (y.val.toFun j) = _
    rw [chaotic_eval top]
    have hb : ∃ j' : Fin (m + 1), j' ≠ l ∧ ∀ i' : Fin 1,
        (cst (y.val.toFun j) : SimplexHom 0 m).toFun i' ≠ j' := by
      obtain ⟨j', hj', hy⟩ := y.property
      exact ⟨j', hj', fun _ => hy j⟩
    show (if hb : _ then _ else _) = _
    rw [dif_pos hb]
    rfl
  · intro q g
    apply sshom_ext
    intro p f
    funext i j
    show V (f.val.toFun i) (g.toFun j) = _
    rw [chaotic_eval bot]
    have ha : ∃ j' : Fin (n + 1), ∀ i' : Fin 1, (cst (f.val.toFun i) : SimplexHom 0 n).toFun i' ≠ j' := by
      obtain ⟨j', hf⟩ := f.property
      exact ⟨j', fun _ => hf i⟩
    show (if hb : _ then _ else _) = _
    by_cases hb : (∃ j' : Fin (m + 1), j' ≠ l ∧ ∀ i' : Fin 1,
        (cst (g.toFun j) : SimplexHom 0 m).toFun i' ≠ j')
    · rw [dif_pos hb]
      have := congrArg (fun s : SSetHom (bdrySimplex n) (horizSlice chaoticBiSimplex 0) =>
        s.app 0 ⟨cst (f.val.toFun i), ha⟩ 0 0) (hc 0 ⟨cst (g.toFun j), hb⟩)
      exact this
    · rw [dif_neg hb]
      show (if ha : _ then _ else _) = _
      rw [dif_pos ha]
      rfl

theorem horn_inv {K : S_mo_344533.SSet} {T : Type} (π : ∀ p, K.obj p → T)
    (hπ : ∀ {p p' : Nat} (f : SimplexHom p' p) (x : K.obj p), π p' (K.map f x) = π p x)
    {m : Nat} (hm : 1 ≤ m) {l : Fin (m + 1)} (top : SSetHom (horn m l) K) (p : Nat)
    (y : (horn m l).obj p) : π p (top.app p y) = π 0 (top.app 0 ⟨cst l, other_ne hm l⟩) := by
  have hl := other_ne hm l
  have hred : ∀ {p' : Nat} (a : SimplexHom 0 p') (y : (horn m l).obj p'),
      π 0 (top.app 0 ((horn m l).map a y)) = π p' (top.app p' y) := by
    intro p' a y
    rw [top.natural, hπ]
  have hedge : ∀ (a b : Fin (m + 1)) (hab : a.val ≤ b.val),
      (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (1 + 1), (edge a b hab).toFun i ≠ j) →
      ∀ ha hb, π 0 (top.app 0 ⟨cst a, ha⟩) = π 0 (top.app 0 ⟨cst b, hb⟩) := by
    intro a b hab he ha hb
    have e0 := hred (vtx 0) ⟨edge a b hab, he⟩
    have e1 := hred (vtx 1) ⟨edge a b hab, he⟩
    have q0 : (horn m l).map (vtx 0) ⟨edge a b hab, he⟩ = ⟨cst a, ha⟩ := by
      apply Subtype.ext; apply shom_ext; intro i; rfl
    have q1 : (horn m l).map (vtx 1) ⟨edge a b hab, he⟩ = ⟨cst b, hb⟩ := by
      apply Subtype.ext; apply shom_ext; intro i; rfl
    rw [q0] at e0
    rw [q1] at e1
    rw [e0, e1]
  have key : ∀ (c : Fin (m + 1)) hc, π 0 (top.app 0 ⟨cst c, hc⟩) = π 0 (top.app 0 ⟨cst l, hl⟩) := by
    intro c hc
    by_cases hcl : c = l
    · subst hcl; rfl
    · obtain ⟨j, hj, hjc⟩ := hc
      have hjc' : c ≠ j := hjc 0
      by_cases hlt : c.val ≤ l.val
      · exact hedge c l hlt ⟨j, hj, edge_ne _ _ _ _ hjc' (fun h => hj h.symm)⟩ _ _
      · have hle : l.val ≤ c.val := by omega
        exact (hedge l c hle ⟨j, hj, edge_ne _ _ _ _ (fun h => hj h.symm) hjc'⟩ _ _).symm
  rw [← hred (vtx 0) y]
  have hy : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1,
      (cst (y.val.toFun 0) : SimplexHom 0 m).toFun i ≠ j := by
    obtain ⟨j, hj, h⟩ := y.property
    exact ⟨j, hj, fun _ => h 0⟩
  have hq : (horn m l).map (vtx 0) y = ⟨cst (y.val.toFun 0), hy⟩ := by
    apply Subtype.ext; apply shom_ext; intro i; rfl
  rw [hq]
  exact key _ hy

theorem axes_horiz_kan (q : Nat) : IsKanComplex (horizSlice axesUnion q) := by
  classical
  intro m hm l top
  have hl := other_ne hm l
  let v0 : Fin (q + 1) → Bool := (top.app 0 ⟨cst l, hl⟩).val.2
  have hv : ∀ p (y : (horn m l).obj p), (top.app p y).val.2 = v0 :=
    horn_inv (K := horizSlice axesUnion q) (fun _ x => x.val.2) (fun _ _ => rfl) hm top
  let U : Fin (m + 1) → Bool := fun b =>
    if hb : (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1, (cst b : SimplexHom 0 m).toFun i ≠ j) then
      (top.app 0 ⟨cst b, hb⟩).val.1 0
    else false
  have hU : (∀ j, v0 j = false) ∨ ∀ b, U b = false := by
    by_cases h : ∀ j, v0 j = false
    · exact Or.inl h
    · right
      intro b
      show (if hb : _ then _ else _) = false
      split
      · rename_i hb
        rcases (top.app 0 ⟨cst b, hb⟩).property with h1 | h2
        · exact h1 0
        · exact absurd (fun j => (congrFun (hv 0 ⟨cst b, hb⟩) j).symm.trans (h2 j)) h
      · rfl
  refine ⟨{ app := fun p f => ⟨(fun i => U (f.toFun i), v0), ?_⟩
            natural := fun _ _ => rfl }, ?_⟩
  · rcases hU with h | h
    · exact Or.inr h
    · exact Or.inl (fun i => h _)
  · intro p y
    apply Subtype.ext
    apply Prod.ext
    · funext i
      show U (y.val.toFun i) = (top.app p y).val.1 i
      have hb : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i' : Fin 1,
          (cst (y.val.toFun i) : SimplexHom 0 m).toFun i' ≠ j := by
        obtain ⟨j, hj, h⟩ := y.property
        exact ⟨j, hj, fun _ => h i⟩
      have hq : (horn m l).map (vtx i) y = ⟨cst (y.val.toFun i), hb⟩ := by
        apply Subtype.ext; apply shom_ext; intro i'; rfl
      have e := congrArg (fun z : (horizSlice axesUnion q).obj 0 => z.val.1 0) (top.natural (vtx i) y)
      rw [hq] at e
      show (if hb : _ then _ else _) = _
      rw [dif_pos hb]
      exact e
    · exact (hv p y).symm

theorem axes_vert_kan (p : Nat) : IsKanComplex (vertSlice axesUnion p) := by
  classical
  intro m hm l top
  have hl := other_ne hm l
  let v0 : Fin (p + 1) → Bool := (top.app 0 ⟨cst l, hl⟩).val.1
  have hv : ∀ q (y : (horn m l).obj q), (top.app q y).val.1 = v0 :=
    horn_inv (K := vertSlice axesUnion p) (fun _ x => x.val.1) (fun _ _ => rfl) hm top
  let U : Fin (m + 1) → Bool := fun b =>
    if hb : (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin 1, (cst b : SimplexHom 0 m).toFun i ≠ j) then
      (top.app 0 ⟨cst b, hb⟩).val.2 0
    else false
  have hU : (∀ j, v0 j = false) ∨ ∀ b, U b = false := by
    by_cases h : ∀ j, v0 j = false
    · exact Or.inl h
    · right
      intro b
      show (if hb : _ then _ else _) = false
      split
      · rename_i hb
        rcases (top.app 0 ⟨cst b, hb⟩).property with h1 | h2
        · exact absurd (fun j => (congrFun (hv 0 ⟨cst b, hb⟩) j).symm.trans (h1 j)) h
        · exact h2 0
      · rfl
  refine ⟨{ app := fun q f => ⟨(v0, fun i => U (f.toFun i)), ?_⟩
            natural := fun _ _ => rfl }, ?_⟩
  · rcases hU with h | h
    · exact Or.inl h
    · exact Or.inr (fun i => h _)
  · intro q y
    apply Subtype.ext
    apply Prod.ext
    · exact (hv q y).symm
    · funext i
      show U (y.val.toFun i) = (top.app q y).val.2 i
      have hb : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i' : Fin 1,
          (cst (y.val.toFun i) : SimplexHom 0 m).toFun i' ≠ j := by
        obtain ⟨j, hj, h⟩ := y.property
        exact ⟨j, hj, fun _ => h i⟩
      have hq : (horn m l).map (vtx i) y = ⟨cst (y.val.toFun i), hb⟩ := by
        apply Subtype.ext; apply shom_ext; intro i'; rfl
      have e := congrArg (fun z : (vertSlice axesUnion p).obj 0 => z.val.2 0) (top.natural (vtx i) y)
      rw [hq] at e
      show (if hb : _ then _ else _) = _
      rw [dif_pos hb]
      exact e

theorem axes_levelwise : IsBiLevelwiseKan axesUnion := ⟨axes_horiz_kan, axes_vert_kan⟩

theorem reedy_rlp (X : BiSSet) {n : Nat} (hX : IsKanFibration (mapHRes (bdryIncl n) X)) {m : Nat}
    (hm : 1 ≤ m) (l : Fin (m + 1))
    (A : ∀ p q (f : SimplexHom p n) (g : SimplexHom q m),
      ((∃ j : Fin (n + 1), ∀ i, f.toFun i ≠ j) ∨ (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, g.toFun i ≠ j)) →
        X.obj p q)
    (hA : ∀ {p₁ p₂ q₁ q₂ : Nat} (a : SimplexHom p₁ p₂) (b : SimplexHom q₁ q₂) f g h h',
      A p₁ q₁ (SimplexHom.comp f a) (SimplexHom.comp g b) h' = X.map a b (A p₂ q₂ f g h)) :
    ∃ B : ∀ p q, SimplexHom p n → SimplexHom q m → X.obj p q,
      (∀ {p₁ p₂ q₁ q₂ : Nat} (a : SimplexHom p₁ p₂) (b : SimplexHom q₁ q₂) f g,
        B p₁ q₁ (SimplexHom.comp f a) (SimplexHom.comp g b) = X.map a b (B p₂ q₂ f g)) ∧
      ∀ p q f g h, B p q f g = A p q f g h := by
  let top : SSetHom (horn m l) (mapH (S_mo_344533.stdSimplex n) X) :=
    { app := fun q g =>
        { app := fun p f => A p q f g.val (Or.inr g.property)
          natural := fun {p₁ p₂} a f => hA a (SimplexHom.id q) f g.val _ _ }
      natural := fun {q₁ q₂} b g => sshom_ext (fun p f => hA (SimplexHom.id p) b f g.val _ _) }
  let bot : SSetHom (S_mo_344533.stdSimplex m) (mapH (bdrySimplex n) X) :=
    { app := fun q g =>
        { app := fun p f => A p q f.val g (Or.inl f.property)
          natural := fun {p₁ p₂} a f => hA a (SimplexHom.id q) f.val g _ _ }
      natural := fun {q₁ q₂} b g => sshom_ext (fun p f => hA (SimplexHom.id p) b f.val g _ _) }
  obtain ⟨lift, h1, h2⟩ := hX m hm l top bot (fun q x => sshom_ext (fun p f => rfl))
  refine ⟨fun p q f g => (lift.app q g).app p f, ?_, ?_⟩
  · intro p₁ p₂ q₁ q₂ a b f g
    have e1' : lift.app q₁ (SimplexHom.comp g b) =
        (mapH (S_mo_344533.stdSimplex n) X).map b (lift.app q₂ g) := lift.natural b g
    show (lift.app q₁ (SimplexHom.comp g b)).app p₁ (SimplexHom.comp f a) = _
    rw [e1']
    show X.map (SimplexHom.id p₁) b ((lift.app q₂ g).app p₁ (SimplexHom.comp f a)) = _
    have e2' : (lift.app q₂ g).app p₁ (SimplexHom.comp f a) =
        X.map a (SimplexHom.id q₂) ((lift.app q₂ g).app p₂ f) := (lift.app q₂ g).natural a f
    rw [e2']
    exact (X.map_comp a (SimplexHom.id p₁) (SimplexHom.id q₂) b _).symm
  · intro p q f g h
    rcases h with hf | hg
    · exact congrArg (fun s : SSetHom (bdrySimplex n) (horizSlice X q) => s.app p ⟨f, hf⟩) (h2 q g)
    · exact congrArg (fun s : SSetHom (S_mo_344533.stdSimplex n) (horizSlice X q) => s.app p f)
        (h1 q ⟨g, hg⟩)

def fδ {n : Nat} (k : Fin (n + 2)) : SimplexHom n (n + 1) :=
  ⟨fun i => if i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩, by
    intro i j hij
    by_cases hi : i.val < k.val <;> by_cases hj : j.val < k.val <;> simp [hi, hj] <;> omega⟩

def fσ {n p : Nat} (k : Fin (n + 2)) (f : SimplexHom p (n + 1)) : SimplexHom p n :=
  ⟨fun i => if h : (f.toFun i).val < k.val then ⟨(f.toFun i).val, by have := k.isLt; omega⟩
    else ⟨(f.toFun i).val - 1, by have := (f.toFun i).isLt; omega⟩, by
    intro i j hij
    have := f.mono i j hij
    by_cases hi : (f.toFun i).val < k.val <;> by_cases hj : (f.toFun j).val < k.val <;>
      simp [hi, hj] <;> omega⟩

theorem fδ_ne {n : Nat} (k : Fin (n + 2)) (i : Fin (n + 1)) : (fδ k).toFun i ≠ k := by
  intro h
  have := congrArg Fin.val h
  simp only [fδ] at this
  split at this <;> simp_all <;> omega

theorem fδ_inj {n : Nat} (k : Fin (n + 2)) (i j : Fin (n + 1)) (h : (fδ k).toFun i = (fδ k).toFun j) :
    i = j := by
  have := congrArg Fin.val h
  simp only [fδ] at this
  apply Fin.ext
  split at this <;> split at this <;> simp_all <;> omega

theorem fδσ {n p : Nat} (k : Fin (n + 2)) (f : SimplexHom p (n + 1)) (hk : ∀ i, f.toFun i ≠ k) :
    SimplexHom.comp (fδ k) (fσ k f) = f := by
  apply shom_ext
  intro i
  have hk' : (f.toFun i).val ≠ k.val := fun h => hk i (Fin.ext h)
  apply Fin.ext
  show ((fδ k).toFun ((fσ k f).toFun i)).val = _
  simp only [fδ, fσ]
  by_cases h1 : (f.toFun i).val < k.val
  · simp [h1]
  · simp only [h1, dite_false]
    have : ¬ ((f.toFun i).val - 1 < k.val) := by omega
    simp only [this, if_false]
    omega

theorem fσ_miss {n p : Nat} (k : Fin (n + 2)) (f : SimplexHom p (n + 1)) (hk : ∀ i, f.toFun i ≠ k)
    (j : Fin (n + 2)) (hjk : j ≠ k) (hj : ∀ i, f.toFun i ≠ j) :
    ∃ j' : Fin (n + 1), ∀ i, (fσ k f).toFun i ≠ j' := by
  have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  refine ⟨⟨if j.val < k.val then j.val else j.val - 1, by split <;> omega⟩, fun i h => ?_⟩
  have e := congrArg Fin.val h
  have hk' : (f.toFun i).val ≠ k.val := fun h => hk i (Fin.ext h)
  have hj' : (f.toFun i).val ≠ j.val := fun h => hj i (Fin.ext h)
  simp only [fσ] at e
  split at e <;> split at e <;> simp_all <;> omega

open Classical in
theorem reedy_bifib (X : BiSSet) (hX : IsReedyFibrant X) : IsBiFibrant X := by
  rw [clause1a]
  intro n m hn hm k l α
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have conv : ∀ {p q : Nat} (f' : SimplexHom p n') (g : SimplexHom q m),
      ((∃ j : Fin (n' + 1), ∀ i, f'.toFun i ≠ j) ∨ (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, g.toFun i ≠ j)) →
      ((∃ j : Fin (n' + 1 + 1), j ≠ k ∧ ∀ i, (SimplexHom.comp (fδ k) f').toFun i ≠ j) ∨
        (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, g.toFun i ≠ j)) := by
    intro p q f' g h
    rcases h with ⟨j', hj'⟩ | hg
    · exact Or.inl ⟨(fδ k).toFun j', fδ_ne k j', fun i e => hj' i (fδ_inj k _ _ e)⟩
    · exact Or.inr hg
  obtain ⟨Γ, hΓn, hΓe⟩ := reedy_rlp X (hX n') hm l
    (fun p q f' g h => α.app p q ⟨(SimplexHom.comp (fδ k) f', g), conv f' g h⟩)
    (fun a b f' g h h' => α.natural a b ⟨(SimplexHom.comp (fδ k) f', g), conv f' g h⟩)
  let BH : ∀ {p q : Nat}, SimplexHom p (n' + 1) → SimplexHom q m → Prop := fun f g =>
    (∃ j : Fin (n' + 1 + 1), j ≠ k ∧ ∀ i, f.toFun i ≠ j) ∨
      (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, g.toFun i ≠ j)
  have hkk : ∀ {p q : Nat} (f : SimplexHom p (n' + 1)) (g : SimplexHom q m),
      ((∃ j : Fin (n' + 1 + 1), ∀ i, f.toFun i ≠ j) ∨ (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, g.toFun i ≠ j)) →
      ¬ BH f g → ∀ i, f.toFun i ≠ k := by
    intro p q f g h hb
    rcases h with ⟨j, hj⟩ | hg
    · by_cases hjk : j = k
      · subst hjk; exact hj
      · exact absurd (Or.inl ⟨j, hjk, hj⟩) hb
    · exact absurd (Or.inr hg) hb
  let A2 : ∀ p q (f : SimplexHom p (n' + 1)) (g : SimplexHom q m),
      ((∃ j : Fin (n' + 1 + 1), ∀ i, f.toFun i ≠ j) ∨ (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, g.toFun i ≠ j)) →
        X.obj p q := fun p q f g _ =>
    if hb : BH f g then α.app p q ⟨(f, g), hb⟩ else Γ p q (fσ k f) g
  have hBHmap : ∀ {p₁ p₂ q₁ q₂ : Nat} (a : SimplexHom p₁ p₂) (b : SimplexHom q₁ q₂) f g,
      BH f g → BH (SimplexHom.comp f a) (SimplexHom.comp g b) := by
    intro p₁ p₂ q₁ q₂ a b f g hb
    rcases hb with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
    · exact Or.inl ⟨j, hj, fun i => h (a.toFun i)⟩
    · exact Or.inr ⟨j, hj, fun i => h (b.toFun i)⟩
  have hA2 : ∀ {p₁ p₂ q₁ q₂ : Nat} (a : SimplexHom p₁ p₂) (b : SimplexHom q₁ q₂) f g h h',
      A2 p₁ q₁ (SimplexHom.comp f a) (SimplexHom.comp g b) h' = X.map a b (A2 p₂ q₂ f g h) := by
    intro p₁ p₂ q₁ q₂ a b f g h h'
    by_cases hb : BH f g
    · have hb' := hBHmap a b f g hb
      show (if hb : _ then _ else _) = X.map a b (if hb : _ then _ else _)
      rw [dif_pos hb, dif_pos hb']
      exact α.natural a b ⟨(f, g), hb⟩
    · have hk := hkk f g h hb
      show (if hb : _ then _ else _) = X.map a b (if hb : _ then _ else _)
      rw [dif_neg hb, ← hΓn]
      by_cases hb' : BH (SimplexHom.comp f a) (SimplexHom.comp g b)
      · rw [dif_pos hb']
        have h'' : (∃ j : Fin (n' + 1), ∀ i, (SimplexHom.comp (fσ k f) a).toFun i ≠ j) ∨
            (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, (SimplexHom.comp g b).toFun i ≠ j) := by
          rcases hb' with ⟨j, hj, hj'⟩ | hg
          · exact Or.inl (fσ_miss k (SimplexHom.comp f a) (fun i => hk (a.toFun i)) j hj hj')
          · exact Or.inr hg
        rw [hΓe _ _ _ _ h'']
        congr 1
        apply Subtype.ext
        apply Prod.ext
        · show SimplexHom.comp f a = SimplexHom.comp (fδ k) (SimplexHom.comp (fσ k f) a)
          exact (congrArg (fun t => SimplexHom.comp t a) (fδσ k f hk)).symm
        · rfl
      · rw [dif_neg hb']
        rfl
  obtain ⟨B, hBn, hBe⟩ := reedy_rlp X (hX (n' + 1)) hm l A2 hA2
  refine ⟨{ app := fun p q x => B p q x.1 x.2
            natural := fun a b x => hBn a b x.1 x.2 }, ?_⟩
  intro p q x
  have hx : (∃ j : Fin (n' + 1 + 1), ∀ i, x.val.1.toFun i ≠ j) ∨
      (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, x.val.2.toFun i ≠ j) := by
    rcases x.property with ⟨j, _, hj⟩ | hg
    · exact Or.inl ⟨j, hj⟩
    · exact Or.inr hg
  show B p q x.val.1 x.val.2 = _
  rw [hBe p q _ _ hx]
  show (if hb : _ then _ else _) = _
  rw [dif_pos x.property]
  rfl

theorem axes_not_reedy : ¬ IsReedyFibrant axesUnion := fun h => axes_not_bifib (reedy_bifib _ h)

/-- Reedy fibrant implies every vertical slice is Kan (cellular induction over Δ^p). -/
abbrev BF (X : BiSSet) (n m : Nat) : Type :=
  ∀ a b, SimplexHom a n → SimplexHom b m → X.obj a b

def BNat {X : BiSSet} {n m : Nat} (B : BF X n m) : Prop :=
  ∀ {a₁ a₂ b₁ b₂ : Nat} (α : SimplexHom a₁ a₂) (β : SimplexHom b₁ b₂) f g,
    B a₁ b₁ (SimplexHom.comp f α) (SimplexHom.comp g β) = X.map α β (B a₂ b₂ f g)

def Hd (X : BiSSet) {p m : Nat} {l : Fin (m + 1)} (top : SSetHom (horn m l) (vertSlice X p))
    {a b : Nat} (φ : SimplexHom a p) (g : SimplexHom b m)
    (hg : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, g.toFun i ≠ j) : X.obj a b :=
  X.map φ (SimplexHom.id b) (top.app b ⟨g, hg⟩)

theorem Hd_nat (X : BiSSet) {p m : Nat} {l : Fin (m + 1)} (top : SSetHom (horn m l) (vertSlice X p))
    {a₁ a₂ b₁ b₂ : Nat} (α : SimplexHom a₁ a₂) (β : SimplexHom b₁ b₂) (φ : SimplexHom a₂ p)
    (g : SimplexHom b₂ m) h h' :
    Hd X top (SimplexHom.comp φ α) (SimplexHom.comp g β) h' = X.map α β (Hd X top φ g h) := by
  have e := top.natural β (⟨g, h⟩ : (horn m l).obj b₂)
  show X.map (SimplexHom.comp φ α) (SimplexHom.id b₁)
    (top.app b₁ ((horn m l).map β (⟨g, h⟩ : (horn m l).obj b₂))) = _
  rw [e]
  exact (X.map_comp (SimplexHom.id p) (SimplexHom.comp φ α) β (SimplexHom.id b₁) _).symm.trans
    (X.map_comp φ α (SimplexHom.id b₂) β _)

def HOK (X : BiSSet) {p m n : Nat} {l : Fin (m + 1)} (top : SSetHom (horn m l) (vertSlice X p))
    (B : BF X n m) (σ : SimplexHom n p) : Prop :=
  ∀ a b f g (hg : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, g.toFun i ≠ j),
    B a b f g = Hd X top (SimplexHom.comp σ f) g hg

def WP (X : BiSSet) {p m n : Nat} (F : SimplexHom n p → BF X n m) : Prop :=
  ∀ (σ : SimplexHom (n + 1) p) {a b : Nat} (φ : SimplexHom a (n + 1)) (g : SimplexHom b m)
    (j0 j1 : Fin (n + 2)), (∀ i, φ.toFun i ≠ j0) → (∀ i, φ.toFun i ≠ j1) →
    F (SimplexHom.comp σ (fδ j0)) a b (fσ j0 φ) g = F (SimplexHom.comp σ (fδ j1)) a b (fσ j1 φ) g

theorem fσδ {n a : Nat} (k : Fin (n + 2)) (ρ : SimplexHom a n) :
    fσ k (SimplexHom.comp (fδ k) ρ) = ρ := by
  apply shom_ext
  intro i
  apply Fin.ext
  show ((fσ k (SimplexHom.comp (fδ k) ρ)).toFun i).val = _
  simp only [fσ, fδ, SimplexHom.comp]
  by_cases h : (ρ.toFun i).val < k.val
  · simp [h]
  · simp only [h, if_false]
    have : ¬ ((ρ.toFun i).val + 1 < k.val) := by omega
    simp [this]

theorem fσ_val {n p : Nat} (k : Fin (n + 2)) (f : SimplexHom p (n + 1)) (i : Fin (p + 1)) :
    ((fσ k f).toFun i).val = if (f.toFun i).val < k.val then (f.toFun i).val else (f.toFun i).val - 1 := by
  simp only [fσ]
  split <;> rfl

theorem fδ_val {n : Nat} (k : Fin (n + 2)) (i : Fin (n + 1)) :
    ((fδ k).toFun i).val = if i.val < k.val then i.val else i.val + 1 := by
  simp only [fδ]
  split <;> rfl

theorem level0 (X : BiSSet) (hX : IsReedyFibrant X) {p m : Nat} (hm : 1 ≤ m) {l : Fin (m + 1)}
    (top : SSetHom (horn m l) (vertSlice X p)) (σ : SimplexHom 0 p) :
    ∃ B : BF X 0 m, BNat B ∧ HOK X top B σ := by
  have no0 : ∀ {a : Nat} (f : SimplexHom a 0), ¬ ∃ j : Fin (0 + 1), ∀ i, f.toFun i ≠ j := by
    intro a f ⟨j, hj⟩
    apply hj 0
    apply Fin.ext
    have h1 := (f.toFun 0).isLt
    have h2 := j.isLt
    omega
  obtain ⟨B, hBn, hBe⟩ := reedy_rlp X (hX 0) hm l
    (fun a b f g h => Hd X top (SimplexHom.comp σ f) g (h.resolve_left (no0 f)))
    (fun α β f g h h' => Hd_nat X top α β (SimplexHom.comp σ f) g _ _)
  exact ⟨B, hBn, fun a b f g hg => hBe a b f g (Or.inr hg)⟩

theorem stepL (X : BiSSet) {n p m : Nat} (hXn : IsKanFibration (mapHRes (bdryIncl (n + 1)) X))
    (hm : 1 ≤ m) {l : Fin (m + 1)} (top : SSetHom (horn m l) (vertSlice X p))
    (F : SimplexHom n p → BF X n m) (hN : ∀ σ, BNat (F σ)) (hH : ∀ σ, HOK X top (F σ) σ)
    (hW : WP X F) (σ : SimplexHom (n + 1) p) :
    ∃ B : BF X (n + 1) m, BNat B ∧ HOK X top B σ ∧
      ∀ (k : Fin (n + 2)) a b (ρ : SimplexHom a n) g,
        B a b (SimplexHom.comp (fδ k) ρ) g = F (SimplexHom.comp σ (fδ k)) a b ρ g := by
  classical
  let A : ∀ a b (f : SimplexHom a (n + 1)) (g : SimplexHom b m),
      ((∃ j : Fin (n + 1 + 1), ∀ i, f.toFun i ≠ j) ∨ (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, g.toFun i ≠ j)) →
        X.obj a b := fun a b f g h =>
    if hb : ∃ j : Fin (n + 1 + 1), ∀ i, f.toFun i ≠ j then
      F (SimplexHom.comp σ (fδ hb.choose)) a b (fσ hb.choose f) g
    else Hd X top (SimplexHom.comp σ f) g (h.resolve_left hb)
  have hAm : ∀ a b f g h (j : Fin (n + 2)) (hj : ∀ i, f.toFun i ≠ j),
      A a b f g h = F (SimplexHom.comp σ (fδ j)) a b (fσ j f) g := by
    intro a b f g h j hj
    have hb : ∃ j : Fin (n + 1 + 1), ∀ i, f.toFun i ≠ j := ⟨j, hj⟩
    show (if hb : _ then _ else _) = _
    rw [dif_pos hb]
    exact hW σ f g _ j hb.choose_spec hj
  have hAh : ∀ a b f g h (hb : ¬ ∃ j : Fin (n + 1 + 1), ∀ i, f.toFun i ≠ j),
      A a b f g h = Hd X top (SimplexHom.comp σ f) g (h.resolve_left hb) := by
    intro a b f g h hb
    show (if hb : _ then _ else _) = _
    rw [dif_neg hb]
  have hcomp : ∀ {a b : Nat} (f : SimplexHom a (n + 1)) (j : Fin (n + 2)) (g : SimplexHom b m) hg,
      (∀ i, f.toFun i ≠ j) →
      F (SimplexHom.comp σ (fδ j)) a b (fσ j f) g = Hd X top (SimplexHom.comp σ f) g hg := by
    intro a b f j g hg hj
    rw [hH (SimplexHom.comp σ (fδ j)) a b (fσ j f) g hg]
    have e : SimplexHom.comp (SimplexHom.comp σ (fδ j)) (fσ j f) = SimplexHom.comp σ f := by
      rw [show SimplexHom.comp (SimplexHom.comp σ (fδ j)) (fσ j f) =
        SimplexHom.comp σ (SimplexHom.comp (fδ j) (fσ j f)) from rfl, fδσ j f hj]
    rw [e]
  have hA : ∀ {a₁ a₂ b₁ b₂ : Nat} (α : SimplexHom a₁ a₂) (β : SimplexHom b₁ b₂) f g h h',
      A a₁ b₁ (SimplexHom.comp f α) (SimplexHom.comp g β) h' = X.map α β (A a₂ b₂ f g h) := by
    intro a₁ a₂ b₁ b₂ α β f g h h'
    by_cases hb : ∃ j : Fin (n + 1 + 1), ∀ i, f.toFun i ≠ j
    · obtain ⟨j, hj⟩ := hb
      rw [hAm _ _ f g h j hj, hAm _ _ (SimplexHom.comp f α) _ h' j (fun i => hj (α.toFun i)), ← hN]
      rfl
    · have hg : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, g.toFun i ≠ j := h.resolve_left hb
      have hg' : ∃ j : Fin (m + 1), j ≠ l ∧ ∀ i, (SimplexHom.comp g β).toFun i ≠ j := by
        obtain ⟨j, hj, hh⟩ := hg
        exact ⟨j, hj, fun i => hh (β.toFun i)⟩
      rw [hAh _ _ f g h hb]
      by_cases hb' : ∃ j : Fin (n + 1 + 1), ∀ i, (SimplexHom.comp f α).toFun i ≠ j
      · obtain ⟨j, hj⟩ := hb'
        rw [hAm _ _ _ _ h' j hj, hcomp _ j _ hg' hj]
        exact Hd_nat X top α β (SimplexHom.comp σ f) g _ _
      · rw [hAh _ _ _ _ h' hb']
        exact Hd_nat X top α β (SimplexHom.comp σ f) g _ _
  obtain ⟨B, hBn, hBe⟩ := reedy_rlp X hXn hm l A hA
  refine ⟨B, hBn, ?_, ?_⟩
  · intro a b f g hg
    rw [hBe a b f g (Or.inr hg)]
    by_cases hb : ∃ j : Fin (n + 1 + 1), ∀ i, f.toFun i ≠ j
    · obtain ⟨j, hj⟩ := hb
      rw [hAm _ _ _ _ (Or.inr hg) j hj, hcomp _ j _ hg hj]
    · rw [hAh _ _ _ _ (Or.inr hg) hb]
  · intro k a b ρ g
    have hk : ∀ i, (SimplexHom.comp (fδ k) ρ).toFun i ≠ k := fun i => fδ_ne k (ρ.toFun i)
    rw [hBe _ _ _ _ (Or.inl ⟨k, hk⟩), hAm _ _ _ _ (Or.inl ⟨k, hk⟩) k hk, fσδ]

theorem W_next (X : BiSSet) {n p m : Nat} (F : SimplexHom n p → BF X n m)
    (G : SimplexHom (n + 1) p → BF X (n + 1) m)
    (hC : ∀ (σ : SimplexHom (n + 1) p) (k : Fin (n + 2)) a b (ρ : SimplexHom a n) g,
        G σ a b (SimplexHom.comp (fδ k) ρ) g = F (SimplexHom.comp σ (fδ k)) a b ρ g) :
    WP X G := by
  have aux : ∀ (σ : SimplexHom (n + 2) p) {a b : Nat} (φ : SimplexHom a (n + 2)) (g : SimplexHom b m)
      (j0 j1 : Fin (n + 3)), j0.val < j1.val → (∀ i, φ.toFun i ≠ j0) → (∀ i, φ.toFun i ≠ j1) →
      G (SimplexHom.comp σ (fδ j0)) a b (fσ j0 φ) g = G (SimplexHom.comp σ (fδ j1)) a b (fσ j1 φ) g := by
    intro σ a b φ g j0 j1 hlt h0 h1
    let k1 : Fin (n + 2) := ⟨j1.val - 1, by have := j1.isLt; omega⟩
    let k0 : Fin (n + 2) := ⟨j0.val, by have := j1.isLt; omega⟩
    have m1 : ∀ i, (fσ j0 φ).toFun i ≠ k1 := by
      intro i e
      have e' := congrArg Fin.val e
      have a0 : (φ.toFun i).val ≠ j0.val := fun h => h0 i (Fin.ext h)
      have a1 : (φ.toFun i).val ≠ j1.val := fun h => h1 i (Fin.ext h)
      rw [fσ_val] at e'
      simp only [k1] at e'
      split at e' <;> omega
    have m0 : ∀ i, (fσ j1 φ).toFun i ≠ k0 := by
      intro i e
      have e' := congrArg Fin.val e
      have a0 : (φ.toFun i).val ≠ j0.val := fun h => h0 i (Fin.ext h)
      have a1 : (φ.toFun i).val ≠ j1.val := fun h => h1 i (Fin.ext h)
      rw [fσ_val] at e'
      simp only [k0] at e'
      split at e' <;> omega
    rw [← fδσ k1 _ m1, ← fδσ k0 _ m0, hC, hC]
    have s1 : SimplexHom.comp (SimplexHom.comp σ (fδ j0)) (fδ k1) =
        SimplexHom.comp (SimplexHom.comp σ (fδ j1)) (fδ k0) := by
      apply shom_ext
      intro i
      show σ.toFun ((fδ j0).toFun ((fδ k1).toFun i)) = σ.toFun ((fδ j1).toFun ((fδ k0).toFun i))
      congr 1
      apply Fin.ext
      rw [fδ_val, fδ_val, fδ_val, fδ_val]
      simp only [k0, k1]
      split_ifs <;> omega
    have s2 : fσ k1 (fσ j0 φ) = fσ k0 (fσ j1 φ) := by
      apply shom_ext
      intro i
      apply Fin.ext
      have a0 : (φ.toFun i).val ≠ j0.val := fun h => h0 i (Fin.ext h)
      have a1 : (φ.toFun i).val ≠ j1.val := fun h => h1 i (Fin.ext h)
      rw [fσ_val, fσ_val, fσ_val, fσ_val]
      simp only [k0, k1]
      split_ifs <;> omega
    rw [s1, s2]
  intro σ a b φ g j0 j1 h0 h1
  rcases Nat.lt_trichotomy j0.val j1.val with hlt | heq | hgt
  · exact aux σ φ g j0 j1 hlt h0 h1
  · have : j0 = j1 := Fin.ext heq
    subst this
    rfl
  · exact (aux σ φ g j1 j0 hgt h1 h0).symm

theorem allLevels (X : BiSSet) (hX : IsReedyFibrant X) {p m : Nat} (hm : 1 ≤ m) {l : Fin (m + 1)}
    (top : SSetHom (horn m l) (vertSlice X p)) :
    ∀ n, ∃ F : SimplexHom n p → BF X n m, (∀ σ, BNat (F σ)) ∧ (∀ σ, HOK X top (F σ) σ) ∧ WP X F := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun σ => (level0 X hX hm top σ).choose, fun σ => (level0 X hX hm top σ).choose_spec.1,
      fun σ => (level0 X hX hm top σ).choose_spec.2, ?_⟩
    intro σ a b φ g j0 j1 h0 h1
    by_cases e : j0 = j1
    · subst e; rfl
    · exfalso
      have e' : j0.val ≠ j1.val := fun h => e (Fin.ext h)
      have a0 : (φ.toFun 0).val ≠ j0.val := fun h => h0 0 (Fin.ext h)
      have a1 : (φ.toFun 0).val ≠ j1.val := fun h => h1 0 (Fin.ext h)
      have := (φ.toFun 0).isLt
      have := j0.isLt
      have := j1.isLt
      omega
  | succ n ih =>
    obtain ⟨F, hN, hH, hW⟩ := ih
    have hs := fun σ => stepL X (hX (n + 1)) hm top F hN hH hW σ
    refine ⟨fun σ => (hs σ).choose, fun σ => (hs σ).choose_spec.1, fun σ => (hs σ).choose_spec.2.1,
      W_next X F _ (fun σ => (hs σ).choose_spec.2.2)⟩

theorem reedy_vert (X : BiSSet) (hX : IsReedyFibrant X) (p : Nat) : IsKanComplex (vertSlice X p) := by
  intro m hm l top
  obtain ⟨F, hN, hH, _⟩ := allLevels X hX hm top p
  refine ⟨{ app := fun q g => F (SimplexHom.id p) p q (SimplexHom.id p) g
            natural := fun {q₁ q₂} b g => hN (SimplexHom.id p) (SimplexHom.id p) b (SimplexHom.id p) g },
    ?_⟩
  intro q x
  show F (SimplexHom.id p) p q (SimplexHom.id p) x.val = _
  rw [hH (SimplexHom.id p) p q (SimplexHom.id p) x.val x.property]
  exact X.map_id p q _

theorem bireedy_levelwise (X : BiSSet) (hX : IsReedyFibrant X)
    (hX' : IsReedyFibrant (transposeBiSSet X)) : IsBiLevelwiseKan X :=
  ⟨fun q => reedy_vert (transposeBiSSet X) hX' q, fun p => reedy_vert X hX p⟩

end OMA.X108P344533

theorem OMA.solution : type_of% @OMA.S_mo_344533.main :=
  ⟨OMA.X108P344533.clause1a, OMA.X108P344533.clause1b,
    fun X hX => ⟨OMA.X108P344533.reedy_bifib X hX, OMA.X108P344533.reedy_vert X hX⟩,
    OMA.X108P344533.bireedy_levelwise,
    ⟨OMA.X108P344533.chaotic_reedy, OMA.X108P344533.chaotic_bifib, OMA.X108P344533.chaotic_levelwise⟩,
    ⟨OMA.X108P344533.horizConst_bifib _, OMA.X108P344533.hD1_not_levelwise,
      OMA.X108P344533.hD1_not_reedy⟩,
    ⟨OMA.X108P344533.axes_levelwise, OMA.X108P344533.axes_not_bifib,
      OMA.X108P344533.axes_not_reedy⟩,
    ⟨OMA.X108P344533.horizConst_bifib _, OMA.X108P344533.hE_levelwise,
      OMA.X108P344533.hE_not_reedy⟩⟩
