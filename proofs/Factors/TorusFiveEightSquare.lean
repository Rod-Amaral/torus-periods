import TorusFiveEightShape

namespace Torus.Eight
open Finset
variable (B : Board)

theorem low_neg : ∀ x : V, low (-x) = low x := by decide +kernel

theorem Board.move (i j : I) (t : V) :
    B.row j t = B.row i (t+low (B.d i j)) := by
  ext u
  rw [B.mem,B.mem,Board.d,Board.d,Board.d,low_sub,low_sub,low_sub]
  constructor <;> intro e <;> linear_combination e

theorem Board.strong (i : I) (h : 3 ≤ (B.row i 0).card) {u v : I} (ne : u≠v)
    (l : low (B.d u v)=0) : mid (B.d u v) ≠ 0 := by
  intro bad
  obtain ⟨t,mem,nz,big⟩ := full _ bad
  have sm := B.loss u v ne l t nz
  rw [B.move i u t, B.distribution i h _ (adds t _ mem (low_mem _))] at sm
  omega

theorem impossible (T : Board) : False := by
  obtain ⟨i,h⟩ := T.large
  have hi : i ∈ T.row i 0 := (T.mem _ _ _).mpr (by rw [Board.d,sub_self];rfl)
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < ((T.row i 0).erase i).card by rw [card_erase_of_mem hi];omega)
  have ij := (mem_erase.mp hj).1.symm
  have a := (T.mem _ _ _).mp (mem_erase.mp hj).2
  let t := mid (T.d i j)
  have nz : t ≠ 0 := T.distinct h ij
  have col : t ∈ colors := mid_mem _ a
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp
    (show 1 < (T.row i t).card by rw [T.distribution i h t col,ite_eq_right nz];decide)
  have b := (T.mem _ _ _).mp hu
  have c := (T.mem _ _ _).mp hv
  have p {k : I} (e : low (T.d i k)=t) : 2*proj t (T.d i k) = 4-proj t (T.d i j) := by
    have ik : i ≠ k := by
      intro he
      subst k
      exact nz (e.symm.trans (by rw [Board.d,sub_self];rfl))
    have jk : j ≠ k := fun he => nz (e.symm.trans (he ▸ a))
    exact lock _ _ a nz e (T.clean i j k ij ik jk)
  have dif : T.d u v=T.d i v-T.d i u := by simp only [Board.d,sub_sub_sub_cancel_right]
  have zero : low (T.d u v)=0 := by rw [dif,low_sub,b,c,sub_self]
  have m := T.strong i h uv zero
  have eq := straight t (T.d u v) col nz zero (by
    rw [dif,proj_sub,mul_sub,p c,p b,sub_self]) m
  have sm := T.pair uv zero m
  rw [eq,T.move i u t,b] at sm
  have dbl : t+t=0 := by
    have e : ∀ x : V, low x + low x=0 := by decide +kernel
    rw [← b,e]
  rw [dbl] at sm
  omega

theorem upper8 : tau 8 8 ≤ 9 := by
  by_contra! h
  obtain ⟨f,cap⟩ := tau_spec (by decide : 0<8) (by decide : 0<8)
  let e : I → Fin (tau 8 8) := Fin.castLE h
  have inj : Function.Injective e := fun _ _ he => Fin.ext (congrArg (fun i : Fin (tau 8 8) => i.val) he)
  obtain ⟨T⟩ := from_cap (fun i => f (e i))
    (fun _ _ _ a b c => cap _ _ _ (inj.ne a) (inj.ne b) (inj.ne c))
  exact impossible T

#print axioms upper8
end Torus.Eight
