import OMAReductions.R_bb6_tetrational_c0de_R1

-- The same round works inside an arbitrary context. Each extra one
-- costs five steps on the outward pass and one step on the way back.
open OMA.S_bb6_tetrational_c0de

private def tick (o : Option Cfg) := o.bind step

private theorem roundTrip (n : ℕ) (L R : List Bool) :
    tick^[6*n+11] (some ⟨.E,L,false,
      List.replicate (n+2) true ++ false::true::false::R⟩) =
    some ⟨.E,L.tail,L.headD false,
      List.replicate n true ++ false::true::false::true::true::true::R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [show 6*(n+1)+11 = (6*n+11+5)+1 by omega,
      Function.iterate_succ_apply', Function.iterate_add_apply]
    change tick (tick^[6*n+11] (some ⟨.E,true::L,false,
      List.replicate (n+2) true ++ false::true::false::R⟩)) = _
    rw [ih]
    rfl

theorem OMA.solution : OMA.R_bb6_tetrational_c0de_R1.H1 := by
  intro X hx a b c k i j ha
  obtain ⟨n,rfl⟩ : ∃ n, a = n+2 := ⟨a-2,by omega⟩
  refine ⟨6*n+11,i-1,j,by omega,?_⟩
  rw [Nat.add_sub_cancel,hx,hx]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  have h := roundTrip n (List.replicate i false)
    (List.replicate b true ++ ((List.replicate c [false,true]).flatten ++
      ((List.replicate k [true,true,true,false,true]).flatten ++ true::List.replicate j false)))
  cases i <;> exact h
