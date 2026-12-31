import OMAStatements.S_bb25_sideway_spikes
import Mathlib.Logic.Function.Iterate

-- Reduction bb25-sideway-spikes.R2 of BB(2,5): does the Sideway Spikes machine ever halt?
-- Credit: @PythonProgrammer77
-- The aligned two-cell rules are from @csjune's public problem note.
-- The clean milestone convention comes from @kkvirani's PR 397314.
-- A left stack lists the nearest symbol first. An outward pair writes
-- 00, 40 or 20, so we store a frame x as [0,x]. The state A reading a
-- blank at the right edge is the only nonlocal case in this proof.

namespace OMA.R_bb25_sideway_spikes_R2
open OMA.S_bb25_sideway_spikes State Symbol

private lemma forward {t : ℕ} {c : Cfg} (h : run t = some c) (k : ℕ) :
    run (t+k) = Nat.iterate (fun o => o.bind step) k (some c) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ,run,ih,Function.iterate_succ_apply']

private lemma expose (d : ℕ) (xs : List Symbol)
    (ok : ∀ x ∈ xs, x = s0 ∨ x = s2 ∨ x = s4) (hit : s2 ∈ xs.take d) :
    ∃ (w : List Bool) (ys : List Symbol),
      w.length < d ∧
      (∀ x ∈ ys, x = s0 ∨ x = s2 ∨ x = s4) ∧
      xs = (w.map fun b => if b then s4 else s0) ++ s2 :: ys := by
  induction d generalizing xs with
  | zero => simp at hit
  | succ d ih =>
    cases xs with
    | nil => simp at hit
    | cons x xs =>
      have tail (y) (hy : y ∈ xs) := ok y (List.mem_cons_of_mem x hy)
      by_cases e : x = s2
      · exact ⟨[],xs,Nat.zero_lt_succ _,tail,by simp [e]⟩
      have inside : s2 ∈ xs.take d := by simpa [Ne.symm e] using hit
      obtain ⟨w,ys,lt,valid,rep⟩ := ih xs tail inside
      rcases ok x (by simp) with hx|hx|hx
      · exact ⟨false::w,ys,Nat.succ_lt_succ lt,valid,by simp [hx,rep]⟩
      · exact (e hx).elim
      · exact ⟨true::w,ys,Nat.succ_lt_succ lt,valid,by simp [hx,rep]⟩

private lemma never (S : Cfg → Prop) (start : ∃ t c, run t = some c ∧ S c)
    (next : ∀ t c, run t = some c → S c → ∃ d : ℕ, 0 < d ∧ ∃ e, run (t+d) = some e ∧ S e) :
    ∀ n, run n ≠ none := by
  have later (n) : ∃ t ≥ n, ∃ c, run t = some c ∧ S c := by
    induction n with
    | zero =>
      obtain ⟨t,c,h,u⟩ := start
      exact ⟨t,Nat.zero_le _,c,h,u⟩
    | succ n ih =>
      obtain ⟨t,ge,c,h,u⟩ := ih
      obtain ⟨d,pos,e,k,v⟩ := next t c h u
      exact ⟨t+d,by omega,e,k,v⟩
  intro n hn
  obtain ⟨t,ge,c,h,_⟩ := later n
  have stopped (k) : run (n+k) = none := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [Nat.add_succ,run,ih]; rfl
  have eq := stopped (t-n)
  rw [Nat.add_sub_of_le ge,h] at eq
  contradiction

-- The 63 short suffixes. The deeper stack and its first symbol are arbitrary.
def H1 : Prop :=
  ∀ w : List Bool, w.length ≤ 5 → ∀ (h : Symbol) (l : List Symbol),
    let top := w.flatMap fun b => [s0, if b then s4 else s0]
    ∃ t : ℕ, 0 < t ∧ t ≤ 443 ∧ ∃ v : List Bool,
      Nat.iterate (fun o => o.bind step) t
        (some ⟨A, top ++ s0 :: s2 :: h :: l, s0, []⟩) =
      some ⟨B, l, h, v.map fun b => if b then s3 else s2⟩

-- The only remaining edge visits have no 20 among the last six
-- outward pairs. This includes short stacks without any 20.
def H2 : Prop :=
  ∀ (xs : List Symbol), (∀ x ∈ xs, x = s0 ∨ x = s2 ∨ x = s4) →
    s2 ∉ xs.take 6 →
    let l := (xs.flatMap fun x => [s0,x]) ++ [s0,s1]
    ∀ t, run t = some ⟨A,l,s0,[]⟩ →
      ∃ d : ℕ, 0 < d ∧ ∃ v : List Bool,
        run (t+d) = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb25_sideway_spikes.main := by
  intro short deep
  let ok (xs : List Symbol) := ∀ x ∈ xs, x = s0 ∨ x = s2 ∨ x = s4
  let L (xs : List Symbol) := (xs.flatMap fun x => [s0,x]) ++ [s0,s1]
  let R (w : List Bool) := w.map fun b => if b then s3 else s2
  let fresh (w : List Bool) : Cfg := ⟨A,[],s0,s3 :: R w⟩
  let out (xs : List Symbol) (w : List Bool) : Cfg :=
    ⟨A, L xs, (R w).headD s0, (R w).tail⟩
  let back (xs : List Symbol) (w : List Bool) : Cfg :=
    ⟨B, (L xs).tail, (L xs).headD s0, R w⟩
  let S := fun c => (∃ w, c = fresh w) ∨ ∃ xs, ok xs ∧ ∃ w, c = out xs w ∨ c = back xs w
  have more (x xs) (hx : x = s0 ∨ x = s2 ∨ x = s4) (h : ok xs) : ok (x::xs) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hx
    · exact h y hy
  apply never S
  · -- @kkvirani's step 116, checked again by definitional equality.
    exact ⟨116,fresh [false,false,false,false,false,false,true,false,true,false,false,true,false],rfl,Or.inl ⟨_,rfl⟩⟩
  intro t c at_t good
  rcases good with ⟨w,rfl⟩|⟨xs,hx,w,rfl|rfl⟩
  · exact ⟨2,by decide,out [] w, forward at_t 2, Or.inr ⟨[],by simp [ok],w,Or.inl rfl⟩⟩
  · -- Right sweep. Exposing the blank is the single nonlocal transition.
    cases w with
    | nil =>
      by_cases h : s2 ∈ xs.take 6
      · obtain ⟨u,ys,lt,hy,rep⟩ := expose 6 xs hx h
        obtain ⟨d,pos,_,v,eq⟩ := short u (by omega) ((L ys).headD s0) (L ys).tail
        have nz : (L ys).headD s0 :: (L ys).tail = L ys := by cases ys <;> rfl
        refine ⟨d,pos,back ys v,?_,Or.inr ⟨ys,hy,v,Or.inr rfl⟩⟩
        rw [forward at_t,rep]
        have el : L ((u.map fun b => if b then s4 else s0) ++ s2 :: ys) =
            (u.flatMap fun b => [s0,if b then s4 else s0]) ++ s0 :: s2 :: L ys := by
          simp [L,List.flatMap_map]
        dsimp only [out]
        rw [el,← nz]
        exact eq
      · obtain ⟨d,pos,v,eq⟩ := deep xs hx h t at_t
        exact ⟨d,pos,fresh v,eq,Or.inl ⟨v,rfl⟩⟩
    | cons a v =>
      cases v with
      | nil =>
        cases a
        · exact ⟨5,by decide,back xs [false,true],forward at_t 5,
            Or.inr ⟨xs,hx,_,Or.inr rfl⟩⟩
        · exact ⟨3,by decide,back xs [true,false],forward at_t 3,
            Or.inr ⟨xs,hx,_,Or.inr rfl⟩⟩
      | cons b v =>
        cases a <;> cases b
        · exact ⟨4,by decide,out (s0::xs) v,forward at_t 4,
            Or.inr ⟨_,more _ _ (Or.inl rfl) hx,v,Or.inl rfl⟩⟩
        · exact ⟨2,by decide,out (s4::xs) v,forward at_t 2,
            Or.inr ⟨_,more _ _ (Or.inr (Or.inr rfl)) hx,v,Or.inl rfl⟩⟩
        · exact ⟨3,by decide,back xs (true::true::v),forward at_t 3,
            Or.inr ⟨xs,hx,_,Or.inr rfl⟩⟩
        · exact ⟨2,by decide,out (s2::xs) v,forward at_t 2,
            Or.inr ⟨_,more _ _ (Or.inr (Or.inl rfl)) hx,v,Or.inl rfl⟩⟩
  · -- Left sweep. Each pop restores a pair of ordinary tape symbols.
    cases xs with
    | nil => exact ⟨2,by decide,fresh (false::w),forward at_t 2,Or.inl ⟨_,rfl⟩⟩
    | cons x ys =>
      have hy : ok ys := fun y h => hx y (List.mem_cons_of_mem x h)
      rcases hx x (by simp) with rfl|rfl|rfl
      · exact ⟨2,by decide,back ys (false::false::w),forward at_t 2,
          Or.inr ⟨ys,hy,_,Or.inr rfl⟩⟩
      · exact ⟨2,by decide,back ys (true::false::w),forward at_t 2,
          Or.inr ⟨ys,hy,_,Or.inr rfl⟩⟩
      · exact ⟨4,by decide,back ys (false::true::w),forward at_t 4,
          Or.inr ⟨ys,hy,_,Or.inr rfl⟩⟩

end OMA.R_bb25_sideway_spikes_R2
