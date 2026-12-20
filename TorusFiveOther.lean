import TorusFiveJoined

/-! The second slope digit is uniquely determined by the two projected values. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ} {G H : Cluster T d a} {i j k l s z h : K}

theorem Join.change_inj (p : Join G H s) (z : K) :
    Function.Injective (G.changeBy H s z) := by
  intro u v e
  have E := congrArg (fun r : K => r*(H.x-G.x)) e
  simp only [changeBy,div_mul_cancel₀ _ (sub_ne_zero.mpr p.diff)] at E
  exact add_left_cancel (sub_left_inj.mp E)

theorem Join.carry_eq (p : Join G H s) :
    rep H.b-rep G.b-rep s*(rep H.x-rep G.x)=5*G.carry H s := by
  have dv := five_dvd (rep H.b-rep G.b-rep s*(rep H.x-rep G.x))
    (by simp only [Int.cast_sub,Int.cast_mul,cast_rep,p.first,sub_self])
  rw [carry,Int.mul_ediv_cancel' dv]

theorem Join.other (p : Join G H s) (z : K) (hj : j ∈ H.rows)
    (e : H.val j l=s*j+h) :
    H.idx j l ∈ (G.field s z (G.changeBy H s z h)).col H.x := by
  let v := G.changeBy H s z h
  obtain ⟨mem,eq⟩ := H.point hj l
  obtain ⟨u,hu⟩ := five_dvd (G.carry H s+rep h-rep z-rep v*(rep H.x-rep G.x)) (by
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,cast_rep]
    unfold v changeBy
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr p.diff),sub_self])
  apply G.base.select (j:=0) (w:=2) (by decide) (Core.limit s v) 0
    (rep G.b+5*rep z-(rep s+5*rep v)*rep G.x) mem (q:=(H.idx j l).val) (by ring)
  · have eq' : G.base.Z (H.idx j l)=rep H.b+5*H.Z j l := eq
    rw [eq',H.loc]
    refine ⟨H.score s h j l-rep v*(rep j+5*rep l)+u,?_⟩
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change rep H.b+5*H.Z j l-(rep s+5*rep v)*(rep H.x+5*(rep j+5*rep l))-
      (rep G.b+5*rep z-(rep s+5*rep v)*rep G.x) = _
    linear_combination 5*(H.score_eq e) + p.carry_eq + 5*hu
  rw [H.loc]
  simp [show (5:K) = 0 by decide]

def buckets (G : Cluster T d a) (s : K) :=
  G.rows.biUnion (fun i => univ.image (fun k => G.val i k-s*i))

theorem mem_buckets : z ∈ G.buckets s ↔ ∃ i ∈ G.rows, ∃ k, G.val i k = s*i+z := by
  simp only [buckets,mem_biUnion,mem_image,mem_univ,true_and,sub_eq_iff_eq_add']

#print axioms Join.other
end Torus.Five.Profile.Cluster
