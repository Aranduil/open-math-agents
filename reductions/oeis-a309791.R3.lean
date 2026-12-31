import OMAStatements.S_oeis_a309791
import Mathlib

/-! Each infinite trajectory has arbitrarily late suffix minima. From such a
minimum to the next increasing label the product of slopes must exceed one.
Only 130 return words can do so. Earlier work of @hristovassilev identified
the increasing labels 0, 2, 4; @chenran818 used the coordinate 24*x-9. -/
namespace OMA.R_oeis_a309791_R3
open OMA.S_oeis_a309791 Filter

/-- Count all first-return words of positive gain. -/
def H1 : Prop :=
  let gain (i : ℕ) := (2 : ℚ)^((i+2)/2+2)/3^((i+3)/2)
  ∃ C : Finset (ℕ × List ℕ), C.card = 130 ∧ ∀ a t, (a,t) ∈ C ↔
    (a=0 ∨ a=2 ∨ a=4) ∧ t.length ≤ 8 ∧ (∀ i ∈ t, i=1 ∨ i=3 ∨ i=5 ∨ i=6 ∨ i=8) ∧
    1 < gain a*(t.map gain).prod

/-- An eligible word starts arbitrarily late at a suffix minimum and ends at the next growth label. -/
def H2 : Prop :=
  let gain (i : ℕ) := (2 : ℚ)^((i+2)/2+2)/3^((i+3)/2)
  ∀ f x : ℕ → ℕ, (∀ j, MapsTo (f j) (x j) (x (j+1))) → ∀ N : ℕ,
    ∃ s n : ℕ, N ≤ s ∧ (let a := f s; let t := (List.range n).map fun j => f (s+1+j);
      (a=0 ∨ a=2 ∨ a=4) ∧ t.length ≤ 8 ∧ (∀ i ∈ t, i=1 ∨ i=3 ∨ i=5 ∨ i=6 ∨ i=8) ∧
      1 < gain a*(t.map gain).prod) ∧
      (f (s+1+n)=0 ∨ f (s+1+n)=2 ∨ f (s+1+n)=4) ∧ ∀ j, x s ≤ x (s+j)

/-- For each of the 130 beginnings, rule out an infinite concatenation of
finite jumps. A jump never falls below its starting value and must begin with
the chosen whole word. The next growth label immediately follows its tail. -/
def H3 : Prop :=
  let gain (i : ℕ) := (2 : ℚ)^((i+2)/2+2)/3^((i+3)/2)
  ∀ (maps : Finset ℕ) (a : ℕ) (t : List ℕ),
  ((a=0 ∨ a=2 ∨ a=4) ∧ t.length ≤ 8 ∧ (∀ i ∈ t, i=1 ∨ i=3 ∨ i=5 ∨ i=6 ∨ i=8) ∧
    1 < gain a*(t.map gain).prod) →
  ¬ ∃ z : ℕ → ℕ, ∀ k, ∃ (L : ℕ) (f x : ℕ → ℕ),
    t.length+1 < L ∧ x 0 = z k ∧ x L = z (k+1) ∧
    f 0=a ∧ ((List.range t.length).map fun j => f (1+j))=t ∧
    (f (1+t.length)=0 ∨ f (1+t.length)=2 ∨ f (1+t.length)=4) ∧
    (∀ j ≤ L, z k ≤ x j) ∧ ∀ j < L, f j ∈ maps ∧ MapsTo (f j) (x j) (x (j+1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a309791.main := by
  classical
  rintro ⟨C,_,hC⟩ ret no maps ⟨x,hx⟩
  choose f hfm hf using hx
  let Occ (w : ℕ × List ℕ) (s : ℕ) : Prop := f s=w.1 ∧
    ((List.range w.2.length).map fun j => f (s+1+j))=w.2 ∧
    (f (s+1+w.2.length)=0 ∨ f (s+1+w.2.length)=2 ∨ f (s+1+w.2.length)=4) ∧
    ∀ j, x s ≤ x (s+j)
  have freq : ∃ᶠ s in atTop, ∃ w ∈ C, Occ w s := by
    apply frequently_atTop.mpr; intro N
    obtain ⟨s,n,hs,ha,hn,hm⟩ := ret f x hf N
    let t := (List.range n).map fun j => f (s+1+j)
    have hl : t.length=n := by simp [t]
    exact ⟨s,hs,(f s,t),(hC _ _).mpr ha,rfl,by simp [hl,t],by simpa [hl] using hn,hm⟩
  obtain ⟨w,hw,hrec⟩ := (frequently_exists_finset C).mp freq
  choose next hge hocc using frequently_atTop.mp hrec
  let st (k : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) (next 0) (fun _ s => next (s+w.2.length+2)) k
  have atst : ∀ k, Occ w (st k) := by intro k; cases k <;> apply hocc
  apply no maps w.1 w.2 ((hC _ _).mp hw)
  refine ⟨fun k => x (st k),fun k => ?_⟩
  let l := st (k+1)-st k
  have hsep : st k+w.2.length+2 ≤ st (k+1) := hge _
  have ht : st k+l=st (k+1) := by dsimp [l]; omega
  obtain ⟨ha,hword,hnext,hmin⟩ := atst k
  refine ⟨l,fun j => f (st k+j),fun j => x (st k+j),by dsimp [l]; omega,by simp,congrArg x ht,
    by simpa using ha,?_,?_,fun j _ => hmin j,fun j _ => ⟨hfm _,hf _⟩⟩
  · simpa only [Nat.add_assoc] using hword
  · simpa only [Nat.add_assoc] using hnext

end OMA.R_oeis_a309791_R3
