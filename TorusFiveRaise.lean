import TorusFiveFixed

/-! A nonzero joining slope to a different block fixes the next digit
    in every whole row of constant value. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ} {G H : Cluster T d a}
variable {i j k l s z : K} {f : K → K}

theorem Join.out (p : Join G H s) (hi : i ∈ G.rows) (hj : j ∈ H.rows)
    (k l : K) : Outside T (G.idx i k) d s := by
  let u := ((H.idx j l).val:ℤ)-(G.idx i k).val
  have e : (u:K) = H.x-G.x := by
    unfold u
    rw [H.loc,G.loc]
    simp [show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [e];exact sub_ne_zero.mpr p.diff
  have out : ¬ (25:ℤ) ∣ u := by
    rintro ⟨q,hq⟩
    exact un (by rw [hq];simp [show (25:K) = 0 by decide])
  let v := rep H.b-rep G.b+5*(H.Z j l-G.Z i k)
  apply cover (d:=d) (j:=0) (v:=v) out (by simp [u]) _ un
  · simp [v,e,show (5:K) = 0 by decide,p.first]
  rw [G.value hi,H.value hj]
  unfold v
  ring

def next (G : Cluster T d a) (f : K → K) (i k : K) :=
  dropDigit (G.Z i k) (f i)

theorem fixed.eq (p : G.fixed f) (hi : i ∈ G.rows) (k : K) :
    G.Z i k = rep (f i) + 5*G.next f i k := Torus.Five.digits (p i hi k)

theorem fixed.raise (p : G.fixed f) (ht : Valid T)
    (hi : i ∈ G.rows) (sn : s ≠ 0) (out : ∀ k, Outside T (G.idx i k) d s) (k : K) :
    (G.next f i k:K)=G.next f i 0 := by
  let S := fiber (G.val i) (f i)
  have all (r : K) : r ∈ S := mem_filter.mpr ⟨mem_univ _,p i hi r⟩
  have size : S.card=5 := by rw [show S=univ by exact eq_univ_of_forall all,card_univ,ZMod.card]
  have q := (G.slice hi (f i)).partial_graph ht (E:={s}) (by simp [sn.symm]) (by
    intro r _ v hv
    rw [mem_singleton.mp hv]
    exact out r)
  exact q.fixed (by change 6 ≤ S.card+_;rw [size,card_singleton]) k (all k) 0 (all 0)

def nextValue (G : Cluster T d a) (f : K → K) (i : K) : K := G.next f i 0

def StableAt (G : Cluster T d a) (f : K → K) :=
  ∀ i ∈ G.rows, ∀ k, (G.next f i k:K)=G.nextValue f i

theorem fixed.from_join (p : G.fixed f) (ht : Valid T) (link : Join G H s)
    (sn : s ≠ 0) (other : H.rows.Nonempty) : G.StableAt f := by
  obtain ⟨j,hj⟩ := other
  exact fun _ hi => p.raise ht hi sn (fun k => link.out hi hj k 0)

#print axioms fixed.from_join
end Torus.Five.Profile.Cluster
