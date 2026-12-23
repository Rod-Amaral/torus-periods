import TorusFiveArborPlay
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def permits (M:Map') (x y:ℕ):Prop :=
  ∀h u:K,0<masses M h u →
   beam (masses M) h u 1+x≤27 ∧ beam (masses M) h u 2+y≤27 ∧
   shifted (M h u%100) (beam (masses M) h u 1) (beam (masses M) h u 2)
     (beam (masses M) h u 0) x y
instance (M:Map') (x y:ℕ):Decidable (permits M x y):=by unfold permits;infer_instance

theorem Level.permitted (H:Level z B C p) (g:3<B) (u:K):
    permits (Plate z C p u) (loss z C (augment p 2 u) 1) (loss z C (augment p 2 u) 2):=by
  intro h v U
  rw [←plateBeam,←plateBeam,←plateBeam]
  let q:=augment p 2 u
  let s:=augment q 3 v
  have E:s≡q [ZMOD (3:ℤ)^3]:=(keep q 1 v).symm
  have F (r:K):loss z C s r=loss z C q r:=by unfold loss;rw [sameFund z C 3 r E]
  have D (r:K) (N:r≠0):farther z h s 3 r+loss z C q r≤27:=by
    obtain ⟨i,J⟩:∃i:K,0<hits z h i s 4:=by
      by_contra! L
      rw [plateAt] at U
      exact U.ne' (sum_eq_zero (s:=univ) (fun i _=>Nat.eq_zero_of_le_zero (L i)))
    obtain ⟨w,W⟩:∃w:K,0<tag z h i s 4 w:=by
      by_contra! L
      have P:=census z h i s 2
      rw [sum_eq_zero (fun k _=>Nat.eq_zero_of_le_zero (L k))] at P
      exact J.ne P
    have V:ActiveAt z h i (augment s 4 w) 3:=(active _ _ _ _ 3).mpr W
    have T:=creditAt H.site.state g.le V r (.inl N)
    rw [at_digit z h i s 3 w r,fresh] at T
    have X:=loss_eq z C s r
    rw [F] at X
    omega
  refine ⟨D 1 (by decide),D 2 (by decide),?_⟩
  have T:=H.play h u v
  unfold Plate
  rw [card_rule]
  apply respect T
  have Q:paid z C s 3=162:=(pay_same z C E).trans (H.expense u)
  intro k l m X Y Z
  apply adjust (p:=s) H.site.state g Q <;> rw [F] <;> first | assumption | rwa [F]

theorem Level.chartAt (H:Level z B C p) (h u:K)
    (N:scene (design z p) u h≠0):
    arrangementOf (Plate z C p u h)∈forms (scene (design z p) u h):=
  Wing.chart (H.rows h u) (H.withinAt h u) N

#print axioms Level.permitted
#print axioms Level.chartAt

end Torus.Pencil.Fuse.Arbor
