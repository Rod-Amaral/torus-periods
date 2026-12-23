import TorusFiveArborOrbitRayEmber
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

theorem three_fixed {f:G q} (A:act f (some x)=some x) (B:act f (some y)=some y)
    (C:act f (some z)=some z) (D:x≠y) (E:x≠z) (F₀:y≠z):f=1:=by
  obtain ⟨g,I,J⟩:=orient (p:=(some x:Pt q)) (r:=some y) (by simpa using D)
  let t:=g*f*g⁻¹
  have move (v:ZMod q) (H:act f (some v)=some v):act t (act g (some v))=act g (some v):=by
    simp only [t,act_mul,cancel,H]
  have P:fixes t:=by unfold fixes;simpa only [I] using move _ A
  have U:act t (some 0)=some 0:=by simpa only [J] using move _ B
  have W:bias t=0:=by simpa using (P.eval 0).symm.trans U
  have R:=move _ C
  have T:act g (some z)≠none:=fun L=>E (Option.some.inj (inj g (I.trans L.symm)))
  have V:act g (some z)≠some 0:=fun L=>F₀ (Option.some.inj (inj g (J.trans L.symm)))
  cases M:act g (some z) with
  | none=>exact (T M).elim
  | some v=>
    have H:v≠0:=fun K=>V (K ▸ M)
    rw [M,P.eval,W,add_zero,Option.some.injEq] at R
    have X:slope t=1:=mul_right_cancel₀ H (R.trans (one_mul _).symm)
    have Z:t=1:=by rw [P.trn X,W,trn_zero]
    exact mul_left_cancel (a:=g) (mul_right_cancel (show g*f*g⁻¹=g*1*g⁻¹ by
      simpa only [mul_one,mul_inv_cancel] using Z))

theorem few_fixed {f:G q} (H:f≠1) :
    (univ.filter (fun v:F=>act f (some v)=some v)).card≤2:=by
  let V:=univ.filter (fun v:F=>act f (some v)=some v)
  have fixed (v) (I:v∈V):act f (some v)=some v:=(mem_filter.mp I).2
  by_contra! L
  obtain ⟨x,I⟩:=card_pos.mp (show 0<V.card from lt_trans (by decide : 0<2) L)
  obtain ⟨y,Y,z,Z,N⟩:=one_lt_card.mp (show 1<(V.erase x).card by
    rw [card_erase_of_mem I];change 2<V.card at L;omega)
  exact H (three_fixed (fixed x I) (fixed y (mem_erase.mp Y).2) (fixed z (mem_erase.mp Z).2)
    (mem_erase.mp Y).1.symm (mem_erase.mp Z).1.symm N)

end
end Torus.Duplex.Dusk
