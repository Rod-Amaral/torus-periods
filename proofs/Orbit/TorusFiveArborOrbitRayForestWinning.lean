import TorusFiveArborOrbitRayForestCover
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {s:Time α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)}

variable {t l:ℕ}

variable [DecidableEq α] [Fintype α] [NeZero h]


theorem Rate.exists' (Z:Rate h b a t) (X:Clean G (steps (b+1)+1))
    (Q:Fintype.card α<2^l) (B:h+l≤t*r):
    ∃f:Sample α h (a*t),∀x,blank G (steps (b+1)) f x →
      (univ.filter (fun i=>blank G (steps (b+1)) f (G.go i x))).card<r+2:=by
  let V:=fun x=>extra (t:=a*t) G (steps (b+1)) r x
  have E:chance (fun f=>∃x∈univ,V x f)<1:=by
    apply lt_of_le_of_lt (chance_sum _ V)
    apply lt_of_le_of_lt (sum_le_sum (s:=univ) (fun x _=>Z.bad X B x))
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast Q)
  obtain ⟨f,F⟩:=chance_avoid E
  exact ⟨f,fun x H=>lt_of_not_ge (fun K=>F ⟨x,mem_univ _,H,K⟩)⟩

end
end Torus.Duplex.Forest
