import OMAStatements.S_mo_380963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380963.main := by
  intro F L _ _ _ _ pb hd x
  have hfin : Module.Finite F L := Module.Finite.of_basis pb.basis
  let j : Fin pb.dim := ⟨pb.dim - 1, by omega⟩
  let f : L →ₗ[F] F × F :=
    (pb.basis.coord j).prod ((pb.basis.coord j).comp (LinearMap.mulLeft F x))
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, Module.finrank_self,
      Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]
    omega)
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hker
  have h : f z = 0 := LinearMap.mem_ker.1 hz
  have h1 : pb.basis.repr z j = 0 := congrArg Prod.fst h
  have h2 : pb.basis.repr (x * z) j = 0 := congrArg Prod.snd h
  refine ⟨x * z, z, hz0, fun i hi => ?_, fun i hi => ?_, rfl⟩
  · have e : i = j := Fin.ext hi
    rw [e]
    exact h2
  · have e : i = j := Fin.ext hi
    rw [e]
    exact h1
