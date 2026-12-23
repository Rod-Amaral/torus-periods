import TorusFiveChainGridLimit
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

theorem upper64 : tau 16 64≤22:=by
  by_contra! h
  obtain ⟨f,cap⟩:=tau_spec (by decide:0<16) (by decide:0<64)
  let e:I23→Fin (tau 16 64):=Fin.castLE h
  have inj:Function.Injective e:=fun _ _ g=>Fin.ext (congrArg (fun i:Fin (tau 16 64)=>i.val) g)
  exact Board.no23 ⟨fun i=>f (e i),fun _ _ _ a b c=>cap _ _ _ (inj.ne a) (inj.ne b) (inj.ne c)⟩

theorem formula48 : exactFormula 48=6912:=Chain.sufficient upper64

theorem sizes : tau 16 64=22 ∧ tau 48 1728=66:=by
  have e:tau 16 64=22:=le_antisymm upper64 lower64
  exact ⟨e,by rw [Weave.one_left.mp formula48,e]⟩

theorem width48 : IsLeast {M | SetPeriod 48 M} 6912:=by
  rw [←formula48]
  exact (all_widths 48 (by decide)).1

theorem periods48 {M:ℕ} : SetPeriod 48 M ↔ 0<M ∧ 6912∣M:=by
  rw [period_iff_formula_dvd (by decide:1<48),formula48]

#print axioms upper64
#print axioms sizes
#print axioms formula48
#print axioms width48
#print axioms periods48

end Torus.Chain
