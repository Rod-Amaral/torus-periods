import TorusFiveInside

/-! Resolve a slope between two blocks one digit further. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ} (G H : Cluster T d a) {i j k l s z h : K}

structure Join (G H : Cluster T d a) (s : K) : Prop where
  diff : H.x ≠ G.x
  first : H.b-G.b = s*(H.x-G.x)
  ok : s ≠ 0 ∨ d=3

theorem Join.swap {G H : Cluster T d a} (p : Join G H s) : Join H G s :=
  ⟨p.diff.symm,by linear_combination -p.first,p.ok⟩

def carry (s : K) := (rep H.b-rep G.b-rep s*(rep H.x-rep G.x))/5
def changeBy (s z h : K) := ((G.carry H s:K)+h-z)/(H.x-G.x)
def field (s z v : K) := G.base.view (j:=0) (w:=2) (by decide)
  (Core.limit s v) 0 (rep G.b+5*rep z-(rep s+5*rep v)*rep G.x)
def score (s z i k : K) :=
  (G.Z i k-rep s*(rep i+5*rep k)-rep z)/5

theorem reg (ok : s ≠ 0 ∨ d=3) (z v : K) : (G.field s z v).regular := by
  rcases ok with sn|last
  · refine Or.inl ⟨show 0 < 2 by decide,?_⟩
    change ¬ (5:ℕ) ∣ s.val + 5*v.val
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [show (5:K) = 0 by decide] using sn
  exact Or.inr last

theorem score_eq (e : G.val i k=s*i+z) :
    G.Z i k-rep s*(rep i+5*rep k)-rep z=5*G.score s z i k := by
  have dv := five_dvd (G.Z i k-rep s*(rep i+5*rep k)-rep z) (by
    unfold val at e
    simp [e,show (5:K) = 0 by decide])
  rw [score,Int.mul_ediv_cancel' dv]

theorem same_col (hi : i ∈ G.rows) (e : G.val i k=s*i+z) (v : K) :
    G.idx i k ∈ (G.field s z v).col G.x ∧
    ((G.field s z v).Y (G.idx i k):K)=(G.score s z i k:K)-v*i := by
  obtain ⟨inside,eq⟩ := G.point hi k
  let w := G.score s z i k-rep v*(rep i+5*rep k)
  have he : G.base.Z (G.idx i k)-(((s.val+5*v.val:ℕ):ℤ))*(G.idx i k).val-
      (rep G.b+5*rep z-(rep s+5*rep v)*rep G.x) = 25*w := by
    rw [G.loc,eq]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change rep G.b+5*G.Z i k-(rep s+5*rep v)*(rep G.x+5*(rep i+5*rep k))-
      (rep G.b+5*rep z-(rep s+5*rep v)*rep G.x) = 25*w
    unfold w
    linear_combination 5*(G.score_eq e)
  constructor
  · apply G.base.select (j:=0) (w:=2) (by decide) (Core.limit s v) 0
      (rep G.b+5*rep z-(rep s+5*rep v)*rep G.x) inside (q:=(G.idx i k).val) (by ring) ⟨_,he⟩
    rw [G.loc]
    simp [show (5:K) = 0 by decide]
  have hy : (G.field s z v).Y (G.idx i k)=w := by
    change (G.base.Z (G.idx i k)-(((s.val+5*v.val:ℕ):ℤ))*(G.idx i k).val-
      (rep G.b+5*rep z-(rep s+5*rep v)*rep G.x))/25=w
    rw [he,Int.mul_ediv_cancel_left _ (by decide : (25:ℤ) ≠ 0)]
  rw [hy]
  simp [w,show (5:K) = 0 by decide]

#print axioms same_col
end Torus.Five.Profile.Cluster
