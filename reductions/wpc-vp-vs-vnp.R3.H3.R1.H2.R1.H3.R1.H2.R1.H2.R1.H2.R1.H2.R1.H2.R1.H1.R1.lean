import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/- 改编自 anthropics/formal-math, vp-vnp/Paper/Pieces.lean 及 Nc/Grp/GroupThm.lean。
Copyright 2026 Anthropic, PBC. Apache-2.0.
以有限集上的表和求和恒等式表示分块和求值两个引理的共同数据。 -/
namespace OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Finset MvPolynomial OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open scoped Classical
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 65536 in
lemma pieces : ∃ p : Prop, p ↔
    ∀ (F : Type) [Field F], (finite_laws F).choose →
    ∀ (dest : Prop), (∀ (A : Subring F) (hA : Algebra.FiniteType ℤ A) (L : Type 1) (ro sl cn ix : L → Type)
    (_ : ∀ j, Fintype (ro j)) (_ : ∀ j, DecidableEq (ro j))
    (_ : ∀ j, Fintype (sl j)) (_ : ∀ j, DecidableEq (sl j))
    (_ : ∀ j, Fintype (cn j)) (_ : ∀ j, DecidableEq (cn j))
    (_ : ∀ j, Fintype (ix j)) (_ : ∀ j, DecidableEq (ix j))
    (a z : ∀ j, sl j → ro j) (d₀ d₁ : ∀ j, cn j → ro j) (lam : L → ℕ) (lab : ∀ j, ix j → Fin (lam j) → Bool)
    (len : ∀ j, ix j → cn j → ℕ)
    (tab : ∀ j (p : ro j) (i : ix j), ({e // a j e = p ∨ z j e = p} → Bool) →
      ((ν : {ν // d₀ j ν = p ∨ d₁ j ν = p}) → Fin (len j i ν) → Bool) → A),
    (∀ j e, a j e ≠ z j e) →
    (∀ j ν, d₀ j ν ≠ d₁ j ν) →
    (∀ j, Function.Injective (lab j)) →
    (∀ j (X : ro j → sl j → Bool), (if ∀ e, X (a j e) e = X (z j e) e then (1 : A) else 0) =
      ∑ i, ∑ g : ∀ ν, Fin (len j i ν) → Bool, ∏ p, tab j p i (fun e => X p e) (fun ν => g ν)) →
    (∀ j (ι : ro j → ix j), (∀ ν, ι (d₀ j ν) = ι (d₁ j ν)) → ∀ p q, ι p = ι q) →
    ∀ (kinds : List (Σ j, ro j)) (a₀ e : ℕ), 300 ≤ e →
    (∀ (Γ S Q : Type) [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
    (mu : Option (((S × Bool) ⊕ Unit) × Γ) → Matrix Q Q A),
    ∃ C v₀ : ℕ, ∀ v, v₀ ≤ v → ∃ K, v ^ e ≤ K ∧ K ≤ C * v ^ e ∧
    ∀ T kk, v ^ a₀ ≤ T → 2 ≤ kk → kk ≤ v ^ 64 →
    ∀ goal : Prop, (∀ (c : ℕ) (cb : Option Γ → Fin c → Bool) (ub U0 load A' ne U1 mm D steps : ℕ) (k : Fin ne → L),
    let Gr := Fin mm
    let AA := K + K
    let Rows := Σ j, ro (k j)
    let Z := Σ j, sl (k j)
    let W := Σ j, cn (k j)
    let Id := (Fin AA × Fin AA × Fin U0) ⊕ (W × Fin U1)
    let In := Fin AA → Fin AA → Fin (U0 + 1)
    let Out := W → Fin U1
    let Site := Fin (AA + A')
    let Row := Bool × Fin AA × Fin AA
    let lg := fun u : ℕ => Nat.log 2 u + 1
    ∀ (part : ∀ j, ro (k j) → Site) (cons : In → Out → Z → Finset Id)
    (num : In → Out → Fin ne → ℕ) (good : In → Out → Fin ne → Prop) (cap : ℕ) (grp : In → Out → Site → Gr),
    let rp := fun (r : Rows) => part r.1 r.2
    let zp := fun (s : Z) (u : Bool) => part s.1 (if u then z (k s.1) s.2 else a (k s.1) s.2)
    let np := fun (v : W) (u : Bool) => part v.1 (if u then d₁ (k v.1) v.2 else d₀ (k v.1) v.2)
    ∀ (party : Id → Bool → Site) (atJ cur : In → Out → ℕ → Finset Id),
    let h0 := fun v => party v false
    let h1 := fun v => party v true
    let holds := fun p v => p = h0 v ∨ p = h1 v
    ((∀ a b j u, party (.inl (a,b,j)) u = Fin.castAdd A' (if u then b else a)) ∧
    (∀ ν i u, party (.inr (ν,i)) u = np ν u) ∧
    (∀ (n : In) (o : Out) x a b i, Sum.inl (a,b,i) ∈ atJ n o x ↔ i.1 < (n a b).1) ∧
    (∀ (n : In) (o : Out) x ν i, Sum.inr (ν,i) ∈ atJ n o x ↔ ν.1.1 < x ∧ i ≤ o ν) ∧
    (∀ n o x u, u ∈ cur n o x ↔ u ∈ atJ n o x ∧ ∀ z : Z, z.1.1 < x → u ∉ cons n o z)) →
    let Channel := (S × Bool) ⊕ Unit
    let Letter := Option (Channel × Γ)
    let emit := fun (o : List Letter) (ch : Channel) => (o.reduceOption.filter fun a => a.1 = ch).map Prod.snd
    let val := fun (i e : Q) (t : ℕ) (u : Unit → List Γ) =>
      ∑ o : Fin t → Letter, if (∀ s, emit (List.ofFn o) (.inl (s,false)) = emit (List.ofFn o) (.inl (s,true))) ∧
        ∀ j, emit (List.ofFn o) (.inr j) = u j then ((List.ofFn o).map mu).prod i e else 0
    let prev := fun (ρ : Fin AA → Row) (p : Fin AA) =>
      if h : p.1 = 0 then 0 else (ρ ⟨p.1 - 1, by omega⟩).2.2.1
    let validRows := fun (ρ : Option S → Fin AA → Row) =>
      ∀ s p, if (ρ s p).1 then (ρ s p).2.1.1 = prev (ρ s) p ∧ (ρ s p).2.2.1 = prev (ρ s) p
        else prev (ρ s) p ≤ (ρ s p).2.1.1 ∧ (ρ s p).2.1 ≤ (ρ s p).2.2
    let cat := fun (X : Fin AA → List Γ) => (List.ofFn X).flatten
    let str := fun (X : Option S → List Γ) =>
      ((univ : Finset (Option S)).toList.flatMap fun s => (X s).map some ++ [none]).flatMap fun a => List.ofFn (cb a)
    let rowOk := fun (d : Row) (X : Fin AA → List Γ) =>
      if d.1 then ∀ b, X b = [] else X d.2.1 ≠ [] ∧ X d.2.2 ≠ [] ∧ ∀ b, X b ≠ [] → d.2.1 ≤ b ∧ b ≤ d.2.2
    let UW := Option (Fin ub → Bool)
    let bits : UW → List Bool := fun y => match y with | none => [] | some w => List.ofFn w
    let count := fun w : List Bool => w.length / ub + 1
    let units : List Bool → ℕ → UW := fun w i => if i < count w then some
      (fun j => (w ++ [true]).getD (i * ub + j) false) else none
    let ids := fun n o z => (univ : Finset Id).toList.filter fun u => u ∈ cons n o z
    let slotBits := fun (t : ℕ) (us : List Id) (y : Id → UW) =>
      (us.flatMap fun u => bits (y u)) ++ List.replicate ((t - us.length) * ub) false
    let role := fun (n : In) (o : Out) (r : Rows) (y : Id → UW) =>
      let j := k r.1
      let t := num n o r.1
      let slots := fun e : {e // a j e = r.2 ∨ z j e = r.2} => ids n o ⟨r.1,e.1⟩
      let ends := {ν // d₀ j ν = r.2 ∨ d₁ j ν = r.2}
      (fun (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y]
          (v : Y → List X) (w : X → Option (Fin ub → Bool)) (a : A) =>
        if ∀ e, ∀ u ∈ v e, w u ≠ none then a else 0) Id _ slots y (
        ∑ i : Fin (t * ub) → ix j,
          ∑ g : ∀ b, ∀ ν : ends, Fin (len j (i b) ν.1) → Bool,
            @ite A (∀ ν : ends,
              let ws := (List.ofFn fun b => List.ofFn (lab j (i b)) ++ List.ofFn (g b ν)).flatten
              count ws = (o ⟨r.1,ν.1⟩).1 + 1 ∧ ∀ h : Fin U1, y (.inr (⟨r.1,ν.1⟩,h)) = units ws h) (@Fintype.decidableForallFintype ends _ (fun _ => Classical.propDecidable _) inferInstance)
            (∏ b : Fin (t * ub), tab j r.2 (i b) (fun e => (slotBits t (slots e) y).getD b false) (g b)) 0)
    let grd := fun (q : Fin (K + 1) → Q) (x : Fin K → List Γ) (ρ : Option S → Fin AA → Row)
        (n : In) (o : Out) (grp : Site → Gr) (g : Gr) (b : Id → UW) =>
      let grids := Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin AA =>
        (List.finite_length_le Γ T).toFinset
      let init := fun (p : Fin AA) (y : Id → UW) =>
        ∑ R ∈ grids, ∑ C ∈ grids,
          @ite A ((∀ s, rowOk (ρ s p) (R s)) ∧ (∀ d, count (str fun s => R s d) = (n p d).1 ∧
              ∀ j : Fin U0, y (.inl (p,d,j)) = units (str fun s => R s d) j) ∧
            (∀ d, count (str fun s => C s d) = (n d p).1 ∧
              ∀ j : Fin U0, y (.inl (d,p,j)) = units (str fun s => C s d) j)) (@instDecidableAnd _ _ (@Fintype.decidableForallFintype (Option S) _ (fun _ => Classical.propDecidable _) inferInstance) inferInstance)
          (Fin.addCases (motive := fun _ => A)
            (fun κ => if ∀ d, R none d = [] then
              ∑ w : Fin T → Letter, if emit (List.ofFn w) = (fun ch => match ch with
                | .inl (s,b) => if b then cat (C (some s)) else cat (R (some s))
                | .inr _ => cat (C none)) then ((List.ofFn w).map mu).prod (q κ.castSucc) (q κ.succ) else 0
              else 0)
            (fun κ => if (∀ s d, R (some s) d = []) ∧ (∀ s d, C s d = []) ∧ cat (R none) = x κ then 1 else 0) p)
          0
      let φ := fun (p : Site) (y : Id → UW) =>
        Fin.addCases (motive := fun _ => (Id → UW) → A)
          (fun d y => init d y * ∏ r : Rows, if rp r = Fin.castAdd A' d then role n o r y else 1)
          (fun e y => 1 * ∏ r : Rows, if rp r = Fin.natAdd AA e then role n o r y else 1) p y
      ∑ y ∈ (fun (V X Y : Type) [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
          (f h : X → V) (e : Y) (seen : Finset X) (α : V → Gr) =>
          univ.filter (fun y : V → X → Y => ∀ p u, ¬ (α p = g ∧ u ∈ seen ∧ (p = f u ∨ p = h u)) → y p u = e))
          Site Id UW h0 h1 none (atJ n o ne) grp,
        @ite A ((∀ u ∈ cur n o ne, grp (h0 u) = g → grp (h1 u) = g → y (h0 u) u = y (h1 u) u) ∧
          (∀ u ∈ cur n o ne, grp (h0 u) = g → grp (h1 u) ≠ g → y (h0 u) u = b u) ∧
          (∀ u ∈ cur n o ne, grp (h0 u) ≠ g → grp (h1 u) = g → y (h1 u) u = b u)) (Classical.propDecidable _)
        (∏ p ∈ univ.filter (fun p => grp p = g), φ p (y p)) 0
    let stepOk := fun (input : ((Fin AA × Fin AA) ⊕ W) → In × Out → Fin D) (fn : ℕ → In × Out → Fin D) (k : ℕ) =>
      (∃ i, fn k = input i) ∨ (∃ c, fn k = fun _ => c) ∨
        ∃ i < k, ∃ j < k, ∃ φ : Fin D → Fin D → Fin D, ∀ x, fn k x = φ (fn i x) (fn j x)
    let oneIn := fun (f g : Id → Site) (d : Site → Gr) (j : Gr) (u : Id) =>
      (d (f u) = j ∧ d (g u) ≠ j) ∨ (d (f u) ≠ j ∧ d (g u) = j)
    let evG := fun n o g => ∑ p ∈ univ.filter (fun p => grp n o p = g),
      ((atJ n o ne : Finset Id).filter (holds p)).card
    let pdG := fun n o g => ∑ r ∈ univ.filter (fun r : Rows => grp n o (rp r) = g),
      (1 + Fintype.card {s // a (k r.1) s = r.2 ∨ z (k r.1) s = r.2}) * num n o r.1
    ∀ (fn : ℕ → In × (W → Fin U1) → Fin D)
      (inp : (Fin (K + K) × Fin (K + K)) ⊕ W → In × (W → Fin U1) → Fin D)
      (kcur : Id → Fin steps)
      (kcut : Id → Fin steps)
      (kcons : Z → Id → Fin steps)
      (knum : Fin ne → Fin steps)
      (kcond : Option (Fin ne) → Fin steps)
      (valid : In → Prop)
      (kgrp : Fin (K + K + A') → Fin steps),
    Function.Injective cb → c ≤ C → 0 < ub → (ub ≤ T ∧ load * ub ≤ T * lg v ^ C) → 0 < U1 →
    (∀ j, Function.Injective (part j)) →
    (∀ n o o' z, (∀ ν : W, ν.1 < z.1 → o ν = o' ν) → cons n o z = cons n o' z) →
    (∀ n o o' x, (∀ ν : W, ν.1 < x → o ν = o' ν) → num n o x = num n o' x) →
    (∀ n o o' x, (∀ ν : W, ν.1 ≤ x → o ν = o' ν) → (good n o x ↔ good n o' x)) →
    (∀ n o z, cons n o z ⊆ cur n o z.1) →
    (∀ n o z, ∀ id ∈ cons n o z,
    (h0 id = zp z false ∧ h1 id = zp z true) ∨
    (h1 id = zp z false ∧ h0 id = zp z true)) →
    (∀ n o (x : Fin ne) e e', e ≠ e' → Disjoint (cons n o ⟨x, e⟩) (cons n o ⟨x, e'⟩)) →
    (∀ n o z, (cons n o z).card ≤ num n o z.1) →
    (∀ n o x, num n o x ≤ cap) →
    (∀ a b x, (inp (.inl (a, b)) x : ℕ) = x.1 a b) →
    (∀ ν x, (inp (.inr ν) x : ℕ) = x.2 ν) →
    (∀ k < steps, stepOk inp fn k) →
    (∀ id x, (fn (kcur id) x : ℕ) = if id ∈ cur x.1 x.2 ne then 1 else 0) →
    (∀ id x, (fn (kcut id) x : ℕ) =
    if id ∈ cur x.1 x.2 ne ∧ grp x.1 x.2 (h0 id) ≠ grp x.1 x.2 (h1 id) then 1 else 0) →
    (∀ z id x, (fn (kcons z id) x : ℕ) = if id ∈ cons x.1 x.2 z then 1 else 0) →
    (∀ y x, (fn (knum y) x : ℕ) = num x.1 x.2 y) →
    (∀ y x, (fn (kcond (some y)) x : ℕ) = 1 ↔ good x.1 x.2 y) →
    (∀ x, (fn (kcond none) x : ℕ) = 1 ↔ valid x.1) →
    (∀ p x, (fn (kgrp p) x : ℕ) = grp x.1 x.2 p) →
    (∀ n, valid n ↔ ∀ p, ∑ b, ((n p b).val + (n b p).val) ≤ load) →
    (U0 < D ∧ U1 ≤ D ∧ mm ≤ D ∧ 1 < D) →
    (∀ r : Rows, ⟨k r.1, r.2⟩ ∈ kinds) →
    (Fintype.card W ≤ v ^ C) →
    (mm ≤ kk * lg v ^ C) →
    (∀ n o, (∀ p, ∑ b, ((n p b).val + (n b p).val) ≤ load) → (∀ x, good n o x) → ∀ g,
    (univ.filter fun p : Fin (K + K) => grp n o (Fin.castAdd A' p) = g).card * kk ≤ C * K) →
    (∀ n o, (∀ p, ∑ b, ((n p b).val + (n b p).val) ≤ load) → (∀ x, good n o x) → ∀ g,
    ((cur n o ne).filter (oneIn (h0) (h1) (grp n o) g)).card * ub * v ^ 300 ≤
      K * T * lg v ^ C) →
    (∀ n o, (∀ p, ∑ b, ((n p b).val + (n b p).val) ≤ load) → (∀ x, good n o x) → ∀ g,
    (evG n o g + pdG n o g) * ub * kk ≤ K * T * lg v ^ C) →
    (D ≤ v ^ C ∧ steps ≤ v ^ C ∧ K + K + A' ≤ v ^ C ∧ ne ≤ v ^ C ∧ U0 ≤ v ^ C ∧ U1 ≤ v ^ C) →
    (∀ (i e : Q) (u : Unit → List Γ) (ℓ : ℕ), ℓ ≤ T → (u ()).length ≤ K * ℓ →
    val i e (K * T) u = ∑ q : Fin (K + 1) → Q, if q 0 = i ∧ q (Fin.last K) = e then
      ∑ ρ : Option S → Fin (K + K) → Row, @ite A (validRows ρ) (Classical.propDecidable _) (
        ∑ n : In, if ∀ p, ∑ b, ((n p b).val + (n b p).val) ≤ load then
          ∑ o : W → Fin U1, if ∀ x, good n o x then
            ∑ b ∈ (fun (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (e : Y) (t : Finset X) =>
              univ.filter (fun b : X → Y => ∀ u, u ∉ t → b u = e)) Id UW none ((cur n o ne).filter (fun u => grp n o (h0 u) ≠ grp n o (h1 u))),
              ∏ g, grd q (fun κ => ((u ()).drop (κ.1 * ℓ)).take ℓ) ρ n o (grp n o) g b
          else 0
        else 0)
      0
    else 0) → goal) → goal) → dest) → dest := by
  exact ⟨_, Iff.rfl⟩

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 65536 in
lemma evaluator : ∃ p : Prop, p ↔
    ∀ (A : Type) [CommRing A] (θ : List Bool → A), (∀ p : A → Prop, p 0 → p 1 → (∀ w, p (θ w)) → (∀ x y, p x → p y → p (x+y)) →
      (∀ x y, p x → p y → p (x*y)) → ∀ x, p x) →
    ∀ (L : Type 1) (ro sl cn ix : L → Type)
    (_ : ∀ j, Fintype (ro j)) (_ : ∀ j, DecidableEq (ro j))
    (_ : ∀ j, Fintype (sl j)) (_ : ∀ j, DecidableEq (sl j))
    (_ : ∀ j, Fintype (cn j)) (_ : ∀ j, DecidableEq (cn j))
    (_ : ∀ j, Fintype (ix j)) (_ : ∀ j, DecidableEq (ix j))
    (a z : ∀ j, sl j → ro j) (d₀ d₁ : ∀ j, cn j → ro j) (lam : L → ℕ) (lab : ∀ j, ix j → Fin (lam j) → Bool)
    (len : ∀ j, ix j → cn j → ℕ)
    (tab : ∀ j (p : ro j) (i : ix j), ({e // a j e = p ∨ z j e = p} → Bool) →
      ((ν : {ν // d₀ j ν = p ∨ d₁ j ν = p}) → Fin (len j i ν) → Bool) → A),
    (∀ j e, a j e ≠ z j e) →
    (∀ j ν, d₀ j ν ≠ d₁ j ν) →
    (∀ j, Function.Injective (lab j)) →
    (∀ j (X : ro j → sl j → Bool), (if ∀ e, X (a j e) e = X (z j e) e then (1 : A) else 0) =
      ∑ i, ∑ g : ∀ ν, Fin (len j i ν) → Bool, ∏ p, tab j p i (fun e => X p e) (fun ν => g ν)) →
    (∀ j (ι : ro j → ix j), (∀ ν, ι (d₀ j ν) = ι (d₁ j ν)) → ∀ p q, ι p = ι q) →
    ∀ (kinds : List (Σ j, ro j)) (Γ S Q : Type) [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
    (mu : Option (((S × Bool) ⊕ Unit) × Γ) → Matrix Q Q A)
    (c : ℕ) (cb : Option Γ → Fin c → Bool)
    (Xx Yy Rr : Type) (nilT : Xx) (push : Xx → Xx → Xx) (hd tl : Xx → Xx)
      (sz lenT : Xx → ℕ) (path : Xx → List Bool)
      (quoteT : Xx → Yy) (ident : Yy) (fst snd : Yy → Yy) (pair : Yy → Yy → Yy) (cond : Yy → Yy → Yy → Yy)
      (app : Yy → Yy → Yy) (coin fail : Yy) (wt bill : Yy → Yy) (read : Xx → Yy)
      (mk : ℕ → A → List (List Bool) → Xx → Rr) (costR : Rr → ℕ) (valR : Rr → A) (billR : Rr → List (List Bool))
      (out : Rr → Xx) (ev : Yy → Xx → List Rr → Prop),
    (closed θ Xx Yy Rr nilT push hd tl sz lenT path quoteT ident fst snd pair cond app coin fail wt bill read mk costR valR billR out ev).choose →
    ∀ (numT : ℕ → Xx) (bitsT : List Bool → Xx) (listT : List Xx → Xx)
    (B I : Type) (body : List (List ℕ) → List (List (List Bool)) → List (List (List Bool)) → B)
    (block : ℕ → ℕ → B → I) (input : List (List Bool) → B → I)
    (both one : List Bool → List Bool → I)
    (place : ℕ → ℕ → List (List (List Bool)) → List (List (List Bool)) → I)
    (encode : I → Xx) (time : ℕ → ℕ → I → ℕ),
    let keys := fun l : List (List (List Bool)) => listT (l.map fun ks => listT (ks.map bitsT))
    let bodyT := fun (f : List (List ℕ)) r s =>
      push (listT (f.map fun l => listT (l.map numT))) (push (keys r) (keys s))
    let bc := fun (ub : ℕ) (kss : List (List (List Bool))) =>
      (kss.map fun ks => (ks.map fun k => ub * 90 + k.length * 60 + 330).sum + 200).sum
    let wc := fun ub (f : List (List ℕ)) (r s : List (List (List Bool))) =>
      (f.map List.length).sum + r.length + bc ub r + bc ub s + 1
    (numT 0 = nilT) →
    (∀ n, numT (n+1) = push nilT (numT n)) →
    (bitsT [] = nilT) →
    (∀ b w, bitsT (b :: w) = push (if b then push nilT nilT else nilT) (bitsT w)) →
    (listT [] = nilT) →
    (∀ x l, listT (x :: l) = push x (listT l)) →
    (∀ q q' f r s, encode (block q q' (body f r s)) = push (numT 0) (push (push (numT q) (numT q')) (bodyT f r s))) →
    (∀ l f r s, encode (input l (body f r s)) = push (numT 1) (push (listT (l.map bitsT)) (bodyT f r s))) →
    (∀ k j, encode (both k j) = push (numT 2) (push (bitsT k) (bitsT j))) →
    (∀ k j, encode (one k j) = push (numT 3) (push (bitsT k) (bitsT j))) →
    (∀ j t r s, encode (place j t r s) = push (numT (4+j)) (push (numT t) (push (keys r) (keys s)))) →
    (∀ T ub q q' f r s, time T ub (block q q' (body f r s)) = T + wc ub f r s) →
    (∀ T ub l f r s, time T ub (input l (body f r s)) = l.length + wc ub f r s) →
    (∀ T ub k j, time T ub (both k j) = k.length + j.length + ub + 1) →
    (∀ T ub k j, time T ub (one k j) = k.length + j.length + ub + 1) →
    (∀ T ub j t r s, time T ub (place j t r s) = t * (ub + 1) + bc ub r + bc ub s + 1) →
    ∃ (GROUP : Yy) (κ : ℕ),
    ∀ (A' K ne U0 U1 : ℕ) (Gr : Type) [DecidableEq Gr] [Fintype Gr] (k : Fin ne → L),
    let AA := K + K
    let Rows := Σ j, ro (k j)
    let Z := Σ j, sl (k j)
    let W := Σ j, cn (k j)
    let Id := (Fin AA × Fin AA × Fin U0) ⊕ (W × Fin U1)
    let In := Fin AA → Fin AA → Fin (U0 + 1)
    let Out := W → Fin U1
    let Site := Fin (AA + A')
    let Row := Bool × Fin AA × Fin AA
    let lg := fun u : ℕ => Nat.log 2 u + 1
    ∀ (part : ∀ j, ro (k j) → Site) (cons : In → Out → Z → Finset Id)
    (num : In → Out → Fin ne → ℕ) (good : In → Out → Fin ne → Prop) (cap : ℕ),
    let rp := fun (r : Rows) => part r.1 r.2
    let zp := fun (s : Z) (u : Bool) => part s.1 (if u then z (k s.1) s.2 else a (k s.1) s.2)
    let np := fun (v : W) (u : Bool) => part v.1 (if u then d₁ (k v.1) v.2 else d₀ (k v.1) v.2)
    ∀ (party : Id → Bool → Site) (atJ cur : In → Out → ℕ → Finset Id),
    let h0 := fun v => party v false
    let h1 := fun v => party v true
    let holds := fun p v => p = h0 v ∨ p = h1 v
    ((∀ a b j u, party (.inl (a,b,j)) u = Fin.castAdd A' (if u then b else a)) ∧
    (∀ ν i u, party (.inr (ν,i)) u = np ν u) ∧
    (∀ (n : In) (o : Out) x a b i, Sum.inl (a,b,i) ∈ atJ n o x ↔ i.1 < (n a b).1) ∧
    (∀ (n : In) (o : Out) x ν i, Sum.inr (ν,i) ∈ atJ n o x ↔ ν.1.1 < x ∧ i ≤ o ν) ∧
    (∀ n o x u, u ∈ cur n o x ↔ u ∈ atJ n o x ∧ ∀ z : Z, z.1.1 < x → u ∉ cons n o z)) →
    ((∀ j, Function.Injective (part j)) ∧
    (∀ n o o' z, (∀ ν : W, ν.1 < z.1 → o ν = o' ν) → cons n o z = cons n o' z) ∧
    (∀ n o o' x, (∀ ν : W, ν.1 < x → o ν = o' ν) → num n o x = num n o' x) ∧
    (∀ n o o' x, (∀ ν : W, ν.1 ≤ x → o ν = o' ν) → (good n o x ↔ good n o' x)) ∧
    (∀ n o z, cons n o z ⊆ cur n o z.1) ∧
    (∀ n o z, ∀ id ∈ cons n o z,
    (h0 id = zp z false ∧ h1 id = zp z true) ∨
    (h1 id = zp z false ∧ h0 id = zp z true)) ∧
    (∀ n o (x : Fin ne) e e', e ≠ e' → Disjoint (cons n o ⟨x, e⟩) (cons n o ⟨x, e'⟩)) ∧
    (∀ n o z, (cons n o z).card ≤ num n o z.1) ∧
    (∀ n o x, num n o x ≤ cap) ) →
    ∀ (q : Fin (K + 1) → Q) (x : Fin K → List Γ) (ρ : Option S → Fin AA → Row)
    (n : In) (o : Out) (grp : Site → Gr) (g : Gr) (key : Site × Id → List Bool)
    (dkey : Fin AA × Fin U0 → List Bool) (tg : Rows → ℕ) (bT bub : List Bool),
    let T := bT.foldl (fun a b => 2 * a + b.toNat) 0
    let ub := bub.foldl (fun a b => 2 * a + b.toNat) 0
    let Channel := (S × Bool) ⊕ Unit
    let Letter := Option (Channel × Γ)
    let emit := fun (o : List Letter) (ch : Channel) => (o.reduceOption.filter fun a => a.1 = ch).map Prod.snd
    let cat := fun (X : Fin AA → List Γ) => (List.ofFn X).flatten
    let str := fun (X : Option S → List Γ) =>
      ((univ : Finset (Option S)).toList.flatMap fun s => (X s).map some ++ [none]).flatMap fun a => List.ofFn (cb a)
    let rowOk := fun (d : Row) (X : Fin AA → List Γ) =>
      if d.1 then ∀ b, X b = [] else X d.2.1 ≠ [] ∧ X d.2.2 ≠ [] ∧ ∀ b, X b ≠ [] → d.2.1 ≤ b ∧ b ≤ d.2.2
    let UW := Option (Fin ub → Bool)
    let bits : UW → List Bool := fun y => match y with | none => [] | some w => List.ofFn w
    let count := fun w : List Bool => w.length / ub + 1
    let units : List Bool → ℕ → UW := fun w i => if i < count w then some
      (fun j => (w ++ [true]).getD (i * ub + j) false) else none
    let ids := fun n o z => (univ : Finset Id).toList.filter fun u => u ∈ cons n o z
    let slotBits := fun (t : ℕ) (us : List Id) (y : Id → UW) =>
      (us.flatMap fun u => bits (y u)) ++ List.replicate ((t - us.length) * ub) false
    let role := fun (n : In) (o : Out) (r : Rows) (y : Id → UW) =>
      let j := k r.1
      let t := num n o r.1
      let slots := fun e : {e // a j e = r.2 ∨ z j e = r.2} => ids n o ⟨r.1,e.1⟩
      let ends := {ν // d₀ j ν = r.2 ∨ d₁ j ν = r.2}
      (fun (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y]
          (v : Y → List X) (w : X → Option (Fin ub → Bool)) (a : A) =>
        if ∀ e, ∀ u ∈ v e, w u ≠ none then a else 0) Id _ slots y (
        ∑ i : Fin (t * ub) → ix j,
          ∑ g : ∀ b, ∀ ν : ends, Fin (len j (i b) ν.1) → Bool,
            @ite A (∀ ν : ends,
              let ws := (List.ofFn fun b => List.ofFn (lab j (i b)) ++ List.ofFn (g b ν)).flatten
              count ws = (o ⟨r.1,ν.1⟩).1 + 1 ∧ ∀ h : Fin U1, y (.inr (⟨r.1,ν.1⟩,h)) = units ws h) (@Fintype.decidableForallFintype ends _ (fun _ => Classical.propDecidable _) inferInstance)
            (∏ b : Fin (t * ub), tab j r.2 (i b) (fun e => (slotBits t (slots e) y).getD b false) (g b)) 0)
    let grd := fun (q : Fin (K + 1) → Q) (x : Fin K → List Γ) (ρ : Option S → Fin AA → Row)
        (n : In) (o : Out) (grp : Site → Gr) (g : Gr) (b : Id → UW) =>
      let grids := Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin AA =>
        (List.finite_length_le Γ T).toFinset
      let init := fun (p : Fin AA) (y : Id → UW) =>
        ∑ R ∈ grids, ∑ C ∈ grids,
          @ite A ((∀ s, rowOk (ρ s p) (R s)) ∧ (∀ d, count (str fun s => R s d) = (n p d).1 ∧
              ∀ j : Fin U0, y (.inl (p,d,j)) = units (str fun s => R s d) j) ∧
            (∀ d, count (str fun s => C s d) = (n d p).1 ∧
              ∀ j : Fin U0, y (.inl (d,p,j)) = units (str fun s => C s d) j)) (@instDecidableAnd _ _ (@Fintype.decidableForallFintype (Option S) _ (fun _ => Classical.propDecidable _) inferInstance) inferInstance)
          (Fin.addCases (motive := fun _ => A)
            (fun κ => if ∀ d, R none d = [] then
              ∑ w : Fin T → Letter, if emit (List.ofFn w) = (fun ch => match ch with
                | .inl (s,b) => if b then cat (C (some s)) else cat (R (some s))
                | .inr _ => cat (C none)) then ((List.ofFn w).map mu).prod (q κ.castSucc) (q κ.succ) else 0
              else 0)
            (fun κ => if (∀ s d, R (some s) d = []) ∧ (∀ s d, C s d = []) ∧ cat (R none) = x κ then 1 else 0) p)
          0
      let φ := fun (p : Site) (y : Id → UW) =>
        Fin.addCases (motive := fun _ => (Id → UW) → A)
          (fun d y => init d y * ∏ r : Rows, if rp r = Fin.castAdd A' d then role n o r y else 1)
          (fun e y => 1 * ∏ r : Rows, if rp r = Fin.natAdd AA e then role n o r y else 1) p y
      ∑ y ∈ (fun (V X Y : Type) [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
          (f h : X → V) (e : Y) (seen : Finset X) (α : V → Gr) =>
          univ.filter (fun y : V → X → Y => ∀ p u, ¬ (α p = g ∧ u ∈ seen ∧ (p = f u ∨ p = h u)) → y p u = e))
          Site Id UW h0 h1 none (atJ n o ne) grp,
        @ite A ((∀ u ∈ cur n o ne, grp (h0 u) = g → grp (h1 u) = g → y (h0 u) u = y (h1 u) u) ∧
          (∀ u ∈ cur n o ne, grp (h0 u) = g → grp (h1 u) ≠ g → y (h0 u) u = b u) ∧
          (∀ u ∈ cur n o ne, grp (h0 u) ≠ g → grp (h1 u) = g → y (h1 u) u = b u)) (Classical.propDecidable _)
        (∏ p ∈ univ.filter (fun p => grp p = g), φ p (y p)) 0
    ∀ b : Id → UW, Function.Injective (Sum.elim key dkey) → 0 < ub →
    (∀ κ, (x κ).length ≤ T) → (∀ s p, (ρ s p).1 = false → (ρ s p).2.1 ≤ (ρ s p).2.2) →
    (∀ r : Rows, kinds[tg r]? = some ⟨k r.1,r.2⟩) →
    let rowFlag := fun (w : Row) (b : Fin AA) =>
      if w.1 then 0 else if b = w.2.1 ∨ b = w.2.2 then 1 else if w.2.1 ≤ b ∧ b ≤ w.2.2 then 2 else 0
    let bodyOf := fun (p : Fin AA) => body
      ((univ : Finset (Option S)).toList.map fun s => (List.ofFn fun b => rowFlag (ρ s p) b).reverse)
      (List.ofFn fun b => ((List.finRange U0).filter fun k => k.1 < (n p b).1).map fun k =>
        key (Fin.castAdd A' p, .inl (p,b,k)))
      (List.ofFn fun b => ((List.finRange U0).filter fun k => k.1 < (n b p).1).map fun k =>
        if b = p then dkey (p, k) else key (Fin.castAdd A' p, .inl (b,p,k)))
    let qn := fun z => (Fintype.equivFin Q z : ℕ)
    let base := fun (p : Fin AA) =>
      Fin.addCases (motive := fun _ => I)
        (fun κ => block (qn (q κ.castSucc)) (qn (q κ.succ)) (bodyOf (Fin.castAdd K κ)))
        (fun κ => input ((x κ).map fun a => List.ofFn (cb (some a))).reverse (bodyOf (Fin.natAdd K κ))) p ::
      ((List.finRange U0).filter fun k => k.1 < (n p p).1).map fun k =>
        both (key (Fin.castAdd A' p, .inl (p,p,k))) (dkey (p, k))
    let step := fun (r : Rows) => place (tg r) (num n o r.1)
      ((univ : Finset {e // a (k r.1) e = r.2 ∨ z (k r.1) e = r.2}).toList.map fun e =>
        ((ids n o ⟨r.1,e.1⟩).map fun u => key (rp r,u)).reverse)
      ((univ : Finset {ν // d₀ (k r.1) ν = r.2 ∨ d₁ (k r.1) ν = r.2}).toList.map fun ν =>
        ((List.finRange U1).filter fun k => k ≤ o ⟨r.1,ν.1⟩).map fun k => key (rp r,.inr (⟨r.1,ν.1⟩,k)))
    let close := ((univ : Finset Id).toList.filter fun u => u ∈ cur n o ne).filterMap fun u =>
      if grp (h0 u) = g then
        if grp (h1 u) = g then some (both (key (h0 u,u)) (key (h1 u,u)))
        else some (one (key (h0 u,u)) (bits (b u)))
      else if grp (h1 u) = g then some (one (key (h1 u,u)) (bits (b u)))
      else none
    let allRows : List Rows := (List.finRange ne).flatMap fun x => (univ : Finset (ro (k x))).toList.map (Sigma.mk x)
    let script :=
      ((List.finRange AA).filter fun p => grp (Fin.castAdd A' p) = g).flatMap base ++
        (allRows.filter fun r => grp (rp r) = g).map step ++ close
    let payload := push (push (bitsT bT) (bitsT bub)) (listT (script.map encode))
    let budget := (bT.length + 1) * (T + 1) + (bub.length + 1) * (ub + 1) + (script.map (time T ub)).sum + script.length
    ∃ runs, ev GROUP payload runs ∧ (∀ r ∈ runs, billR r = [] ∧ costR r ≤ κ * budget) ∧
      (runs.map valR).sum = grd q x ρ n o grp g b ∧
      (runs ≠ [] → (∀ p, grp (Fin.castAdd A' p) = g → ∑ b, ((n p b : ℕ) + n b p) ≤
        2 * ((T + AA * (Fintype.card S + 1)) * c / ub + AA)) ∧
        ∀ r : Rows, grp (rp r) = g → ∃ ι : Fin (num n o r.1 * ub) → ix (k r.1),
          ∀ ν : {ν // d₀ (k r.1) ν = r.2 ∨ d₁ (k r.1) ν = r.2},
            (o ⟨r.1, ν.1⟩ : ℕ) = (∑ j, (lam (k r.1) + len (k r.1) (ι j) ν.1)) / ub) := by
  exact ⟨_, Iff.rfl⟩

def H1 : Prop := treeData.choose → pieces.choose

def H2 : Prop := evaluator.choose

def H3 : Prop := pieces.choose → evaluator.choose → simulation.choose → ∀ (K : Type) [Field K], (finite_laws K).choose →
    ∃ (A : Subring K) (_ : Algebra.FiniteType ℤ A) (θ : List Bool → A) (h C₀ v₀ : ℕ),
      (Function.support θ).Finite ∧ 17 ≤ h ∧ (cuts θ (16 * h) C₀ v₀).choose

theorem main : H1 → H2 → H3 → OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := fun f g h t => h (f t) g
end OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
