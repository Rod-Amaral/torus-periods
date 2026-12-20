import TorusFiveBoard

/-! A digit constant on whole rows is itself a partial graph
    avoiding every nonzero slope seen in another block. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ} {G H : Cluster T d a}
variable {i j k s z : K} {f : K → K}

def fixed (G : Cluster T d a) (f : K → K) :=
  ∀ i ∈ G.rows, ∀ k, G.val i k=f i

theorem fixed.pile (p : G.fixed f) (hi : i ∈ G.rows) (e : f i=s*i+z) :
    (fiber (G.val i) (s*i+z)).card=5 := by
  have eq : fiber (G.val i) (s*i+z)=univ := eq_univ_of_forall (fun k =>
    mem_filter.mpr ⟨mem_univ _,(p i hi k).trans e⟩)
  rw [eq,card_univ,ZMod.card]

theorem fixed.weight (p : G.fixed f) (hi : i ∈ G.rows) (e : f i=s*i+z) :
    G.weight s z i=5 := by
  rw [Cluster.weight,ite_eq_left hi,p.pile hi e]

theorem fixed.clean (p : G.fixed f) (ht : Valid T)
    (hi : i ∈ G.rows) (hj : j ∈ G.rows) (hk : k ∈ G.rows)
    (ji : f j ≠ f i) (ki : f k ≠ f i)
    (e : (f j-f i)*(k-i)=(f k-f i)*(j-i)) : j=k := by
  have nj : j ≠ i := fun eq => ji (congrArg f eq)
  have nk : k ≠ i := fun eq => ki (congrArg f eq)
  let s := (f j-f i)/(j-i)
  let z := f i-s*i
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr ji) (sub_ne_zero.mpr nj)
  have sk : s=(f k-f i)/(k-i) :=
    (div_eq_div_iff (sub_ne_zero.mpr nj) (sub_ne_zero.mpr nk)).mpr e
  have a : f i=s*i+z := by unfold z;ring
  have b : f j=s*j+z := by
    have q : s*(j-i)=f j-f i := div_mul_cancel₀ _ (sub_ne_zero.mpr nj)
    unfold z
    linear_combination -q
  have c : f k=s*k+z := by
    have q : s*(k-i)=f k-f i := by rw [sk,div_mul_cancel₀ _ (sub_ne_zero.mpr nk)]
    unfold z
    linear_combination -q
  by_contra jk
  have h := (G.rule ht s z (Or.inl sn)).three i j k nj.symm nk.symm jk
  rw [p.weight hi a,p.weight hj b,p.weight hk c] at h
  omega

theorem fixed.avoids (p : G.fixed f) (ht : Valid T) (link : Join G H s)
    (other : H.rows.Nonempty) (hi : i ∈ G.rows) (hj : j ∈ G.rows) (ij : i ≠ j) :
    f j-f i ≠ s*(j-i) := by
  intro e
  obtain ⟨r,hr⟩ := other
  have occ : (H.buckets s).Nonempty := ⟨_,mem hr s 0⟩
  let z := f i-s*i
  have a := p.pile hi (s:=s) (z:=z) (by unfold z;ring)
  have b := p.pile hj (s:=s) (z:=z) (by unfold z;linear_combination e)
  have := link.pair_bound (z:=z) ht hi hj ij occ (by omega) (by omega)
  omega

#print axioms fixed.clean
#print axioms fixed.avoids
end Torus.Five.Profile.Cluster
