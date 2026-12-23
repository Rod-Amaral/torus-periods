import TorusFivePivotRatio
namespace Torus.Mirror.Pivot
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}


theorem cost_sub (S:Finset F) (x y:F) : cost S (x-y)≤cost S x+cost S y:=by
  have:=cost_back S (x-y) y
  rwa [sub_add_cancel,add_comm] at this

theorem reach (wide:p<W.card^2) (nz:z≠0)
    (price:∀a∈W,∀b∈W,cost S (a*b*z)≤e) (x:F) : cost S x≤8*e:=by
  let B:=W×ˢW
  obtain ⟨c,hc⟩:=many B (by rw [show B=W×ˢW by rfl,card_product,←sq];exact wide)
  obtain ⟨a,ha,b,hb,u,hu,v,hv,ne,r⟩:=ratio wide c
  let t:=(u-v)*z
  have f:t≠0:=mul_ne_zero (sub_ne_zero.mpr ne) nz
  have C (y:F) (hy:y∈B.image (viewAt c)) : cost S (t*y)≤4*e := by
    obtain ⟨⟨j,l⟩,h,rfl⟩:=mem_image.mp hy
    obtain ⟨hj,hl⟩:=mem_product.mp h
    have H: t*viewAt c (j,l)=(u*j*z-v*j*z)+(a*l*z-b*l*z):=by
      simp only [t,viewAt]
      linear_combination z*l*r
    rw [H]
    apply (cost_add S _ _).trans
    have p₁:cost S (u*j*z-v*j*z)≤e+e:=(cost_sub S _ _).trans (Nat.add_le_add (price _ hu _ hj) (price _ hv _ hj))
    have p₂:cost S (a*l*z-b*l*z)≤e+e:=(cost_sub S _ _).trans (Nat.add_le_add (price _ ha _ hl) (price _ hb _ hl))
    omega
  obtain ⟨r,hr,l,hl,eq⟩:=cover hc (x/t)
  have E:x=t*r-t*l:=by rw [←mul_sub,←eq,mul_div_cancel₀ _ f]
  rw [E]
  exact (cost_sub S _ _).trans ((Nat.add_le_add (C _ hr) (C _ hl)).trans (by omega))

theorem global (wide:p<W.card^2) (nz:z≠0)
    (price:∀a∈W,∀b∈W,cost S (a*b*z)≤e) (room:32*e<S.card) :
    3*p<4*S.card := by
  have v:=sum_le_sum (s:=univ) (fun x (_:x∈(univ:Finset F))=>reach wide nz price x)
  rw [average,sum_const,card_univ,ZMod.card,smul_eq_mul] at v
  have r:=Nat.mul_lt_mul_of_pos_left room (Tree.prime p).pos
  have t:4*(p-S.card)<p:=by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le S.card)
    nlinarith only [v,r]
  omega

#print axioms reach
#print axioms global

end
end Torus.Mirror.Pivot
