import TorusFiveArborBellReal
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Bell
open Genuine

def Fits (m k:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀u:ℤ→ℤ,Local m u → (pick m u f V).card≤k

theorem single_sum (u:Play m) (f:ι→Point) (V:Finset ι):
    ((pick m u.val f V).card:ℤ)=∑i∈V,hit u (f i):=by
  simp only [pick,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,hit]

theorem supplied (hm:0<m) (hn:0<n) (C:m.Coprime n) (H:FullCount (m*n) k f V):
    Made m n (demand m n k f V):=by
  obtain ⟨α,g,U,_,L⟩:=H
  have K:demand m n k f V=(fun u v=>∑i∈U,hit u (g i)*hit v (g i)):=by
    funext u v
    obtain ⟨w,W⟩:=compose C u v
    have X:=congrArg (fun x:ℕ=>(x:ℤ)) (L.every (Nat.mul_pos hm hn) w.property)
    rw [Nat.cast_add,single_sum w,single_sum w] at X
    simp only [W] at X
    unfold demand
    omega
  rw [K]
  exact Made.sum (F:=fun i=>atom m n (g i) (g i)) (fun _ _=>.unit _ _)

theorem is_fit (C:m.Coprime n) (H:Positive (demand m n k f V)):Fits (m*n) k f V:=by
  intro u U
  let v:Play (m*n):=⟨u,U⟩
  have K:=H (partL v) (partR v)
  rw [demand,←pick_hits,sub_nonneg] at K
  rw [pick_mul (u:=u) (v:=u) C (fun _=>.refl _) (fun _=>.refl _)]
  exact Int.ofNat_le.mp K

theorem board (hp:p.Prime) (hq:q.Prime) (C:p.Coprime q) (K:2≤k):
    ∃(ι:Type) (V:Finset ι) (f:ι→Point),demand p q k f V=gap p q:=by
  obtain ⟨α,S,l,r,_,F⟩:=(higher hp hq K).list hp.pos hq.pos
  have A (i:α):∃P,Same p P (l i) ∧ Same q P (r i):=by
    obtain ⟨P,X,Y,Z,W⟩:=glue (r:=p) (s:=p) (u:=q) (v:=q)
      ((C.mul_right C).mul_left (C.mul_right C)) (l i) (r i)
    exact ⟨P,⟨X,Y⟩,Z,W⟩
  choose z L using A
  refine ⟨α,S,z,?_⟩
  funext u v
  have E (i:α):hit u (l i)*hit v (r i)=hit u (z i)*hit v (z i):=by
    rw [same_hit (L i).1,same_hit (L i).2]
  have T:=F u v
  simp only [E] at T
  unfold demand
  omega

theorem at_pair (hp:p.Prime) (hq:q.Prime) (C:p.Coprime q) (K:2≤k):
    ∃(ι:Type) (V:Finset ι) (f:ι→Point),Fits (p*q) k f V ∧
      V.card+(p+q-2)=p*q*k ∧ ¬FullCount (p*q) k f V:=by
  obtain ⟨α,S,z,F⟩:=board hp hq C K
  have W:=demand_mass hp.pos hq.pos k z S
  rw [F,weight hp.pos hq.pos] at W
  have:=hp.two_le
  refine ⟨α,S,z,is_fit C (by rw [F];exact nonneg _ _),by omega,fun H=>?_⟩
  have A:=supplied hp.pos hq.pos C H
  rw [F] at A
  exact obstruction hp hq A

end Bell


end Rect

end Torus.Projection.Energy.Fill
