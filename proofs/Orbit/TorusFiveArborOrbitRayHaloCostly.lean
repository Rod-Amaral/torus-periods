import TorusFiveArborOrbitRayHaloSplit
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


theorem Cluster.sync (Z:Cluster F x y P i j R h n s U) (d:ℕ) (D:d≤a-s):
    Together F x y i j U d:=by
  induction d with
  | zero=>intro u _ v _;simp [Int.ModEq]
  | succ d ih=>exact Z.lift D (ih (by omega))

theorem Cluster.impossible (Z:Cluster F x y P i j R h n s U):False:=by
  obtain ⟨u,I⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) Z.thick)
  let A:=Icc (a-s) a
  let f:=depthAt F x y i j u
  have E:=(sum_card_fiberwise_eq_card_filter U A f)
  have D (v) (J:v∈U):f v∈A:=
    mem_Icc.mpr ⟨(distance_le (Nat.sub_le a s)).mpr (Z.sync _ le_rfl u I v J),
      distance_bound _ _ _⟩
  rw [filter_true_of_mem D] at E
  have V:U.card≤A.card*n:=by
    rw [←E,←smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun d _=>Z.sparse (d:=d) I (fun _ J=>(mem_filter.mp J).2))
  have C:A.card≤s+1:=by unfold A;rw [Nat.card_Icc];omega
  have :=V.trans (Nat.mul_le_mul_right n C)
  have K:=Z.cover
  have M:=Z.gain.rare
  nlinarith

theorem single_price (G:Gains q R h n s) (S:Single F x y P i):
    R+1≤(stash F x (live F x P)).card:=by
  by_contra! L
  have Z:Cheap F x y P i R h n s:=⟨S,G,by omega⟩
  obtain ⟨j,U,H⟩:=Z.cluster
  exact H.impossible

end
end Torus.Duplex.Ridge.Halo
