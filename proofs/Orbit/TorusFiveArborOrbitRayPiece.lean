import TorusFiveArborOrbitRayRootList

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

variable [Fintype K]

def piece (t z:I→K) (G:Plane K) (i:I):Finset (Bool→K):=
  (traceOn t z i G).roots.toFinset.image (linePt t z i)

theorem Envelope.in_piece (A:Envelope t z d F) (V:G∣F) {x:Bool→K} (M:x∈piece t z G i):
    MvPolynomial.eval x G=0:=by
  obtain ⟨s,L,rfl⟩:=mem_image.mp M
  rw [←traceOn_eval]
  exact (mem_roots (A.factor V i).1).mp (Multiset.mem_toFinset.mp L)

theorem Envelope.separate (A:Envelope t z d F) (V:G∣F) (E:i≠j):
    Disjoint (piece t z G i) (piece t z G j):=by
  rw [Finset.disjoint_left]
  intro x M N
  have B:=A.in_piece V M
  obtain ⟨s,_,rfl⟩:=mem_image.mp M
  obtain ⟨u,_,L⟩:=mem_image.mp N
  have Y:u=s:=congrFun L false
  subst u
  have Z:z j-t j*s=z i-t i*s:=congrFun L true
  have W:s=slope t z i j:=by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (A.cloud.inj.ne E))
    linear_combination Z + A.cloud.ident E
  subst s
  apply pow_ne_zero 2 (A.cloud.fence_pass E)
  rw [←eval_pow,←A.along,traceOn_eval]
  obtain ⟨H,rfl⟩:=V
  rw [map_mul,B,zero_mul]

theorem Envelope.root_bound (A:Envelope t z d F) (V:G∣F):
    G.totalDegree*Fintype.card I≤2*(univ.biUnion (piece t z G)).card:=by
  rw [card_biUnion (fun _ _ _ _ E=>A.separate V E),mul_sum,mul_comm G.totalDegree,
    ←card_univ,←sum_const_nat (f:=fun _:I=>G.totalDegree) (fun _ _=>rfl)]
  apply sum_le_sum
  intro i _
  have B:Function.Injective (linePt t z i):=fun _ _ e=>congrFun e false
  rw [piece,card_image_of_injective _ B]
  exact A.enough V i

theorem Envelope.low [CharP K p] (A:Envelope t z d F)
    (fixed:∀x:K,x^p=x) (N:Fintype.card K=p) (R:129*d+128≤p)
    (P:Prime G) (V:G∣F):G.totalDegree≤2:=by
  have E:=A.count
  have B:=A.bound
  have J:G.totalDegree≤2*d:=by
    obtain ⟨i⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card I by omega)
    exact (deg_dvd (show F≠0 from fun e=>A.along_ne i (by rw [e,map_zero])) V).trans B
  apply small_component fixed P (by omega) _ _ (A.root_bound V) (by omega) (by omega)
  intro x H
  obtain ⟨i,_,M⟩:=mem_biUnion.mp H
  exact A.in_piece V M

end
end Torus.OrbitRay.Jet
