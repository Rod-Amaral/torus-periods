import TorusFiveArborTallUnit
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}


namespace Tall
open Torus.Shear
variable {f:ι→Point} {M N:ℕ} {S:Finset ι} {r:ℤ} {A B:Point}

theorem Graph.toll (P:p.Prime) (M:0<m) (C:Cap (p^m) (p^(m+h)) f)
    (Q:Graph p m f E) (D:t<E.card):
    E.card-1+bill p m t≤budget p m h:=by
  let e:Fin E.card ≃ ↥E := (Finset.equivFin E).symm
  let w:=fun i:Fin E.card=>(e i).val
  let g:=f ∘ w
  have I:Function.Injective w:=fun _ _ K=>e.injective (Subtype.ext K)
  have L:Cap (p^m) (p^(m+h)) g:=
    fun i j l ij il jl=>C _ _ _ (I.ne ij) (I.ne il) (I.ne jl)
  have R:Graph p m g univ:=fun i _ j _ N=>Q _ (e i).property _ (e j).property (I.ne N)
  obtain ⟨i,U,K⟩:=weightLong P R.follows m (zero_add m) (t:=t) (by simpa using D)
    (by intro i _ j _;simp)
  let T:=(univ:Finset (Fin E.card)).erase i
  have H (j) (J:j∈T):=R i U j (mem_erase.mp J).2 (mem_erase.mp J).1.symm
  have A:=le_trans K (sum_le_sum (s:=T) fun j J=>
      charge_pair P (h:=h) (A:=g i) (B:=g j) (H j J))
  simp only [pow_zero,one_mul,card_univ,Fintype.card_fin,Torus.PrimeBudget.both,
    sum_add_distrib] at A
  have B:=restricted P M L (notMem_erase i univ) H
  have F:=Torus.PrimeBudget.limit P M L T (notMem_erase i univ)
  change (∑j∈T,long p m (g i) (g j))≤p^m-p^(m-1) at B
  have := Nat.pow_le_pow_right P.pos (Nat.sub_le m 1)
  unfold budget
  omega

theorem Graph.density (P:p.Prime) (M:0<m) (C:Cap (p^m) (p^(m+h)) f)
    (Q:Graph p m f E) (D:b≤m):
    (p+b*(p-1))*E.card≤p*(budget p m h+p^b):=by
  by_cases Z:E.card=0
  · simp [Z]
  have N:E.card-1<E.card:=by omega
  have B:=Nat.mul_le_mul_left p (Q.toll P M C N)
  have V:=scale P D (E.card-1)
  have Y:E.card-1+1=E.card:=by omega
  rw [Y] at V
  nlinarith [congrArg (fun x:ℕ=>p*x) Y]

end Tall

end Torus.Compression.Pivot.Majority.Rays.Fan
