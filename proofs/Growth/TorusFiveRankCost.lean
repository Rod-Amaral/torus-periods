import TorusFiveSurgeCount
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

def Cost (S:Finset ℕ) (B:ℕ) : Prop := ∀X, mass S X≤B*X

theorem Cost.mono (h:Cost T B) (sub:S⊆T) : Cost S B:=by
  intro X
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)).trans (h X)

theorem Cost.raise (h:Cost S B) (le:B≤A) : Cost S A :=
  fun X=>(h X).trans (Nat.mul_le_mul_right X le)

theorem Cost.add (h:Cost S B) (g:Cost T A) : Cost (S∪T) (B+A):=by
  intro X
  rw [add_mul]
  have z:mass (S∪T) X + mass (S∩T) X=mass S X +mass T X:=sum_union_inter
  unfold mass
  exact (Nat.le.intro z).trans (Nat.add_le_add (h X) (g X))

def across (S:Finset ℕ) (T:ℕ→Finset ℕ) := S.biUnion fun p=>(T p).image (fun n=>p*n)

def join (S T:Finset ℕ) := across S (fun _=>T)

theorem mem_across {f:ℕ→Finset ℕ} (a:p∈S) (b:m∈f p) : p*m∈across S f :=
  mem_biUnion.mpr ⟨p,a,mem_image.mpr ⟨m,b,rfl⟩⟩

theorem mem_join (a:p∈S) (b:m∈T) : p*m∈join S T := mem_across (f:=fun _=>T) a b

theorem unite_le {α:Type} [DecidableEq α] (I:Finset α) (f:α→Finset ℕ) (X:ℕ) :
    mass (I.biUnion f) X ≤ ∑ j∈I,mass (f j) X:=by
  induction I using Finset.induction_on with
  | empty => simp [mass]
  | @insert j I no ih =>
    have e:(insert j I).biUnion f=f j ∪ I.biUnion f:=by ext; simp
    rw [e,sum_insert no]
    apply le_trans _ (Nat.add_le_add_left ih _)
    have z:mass (f j∪I.biUnion f) X + mass (f j∩I.biUnion f) X=mass (f j) X +mass (I.biUnion f) X:=sum_union_inter
    exact Nat.le.intro z

theorem image_le (S:Finset ℕ) (f:ℕ→ℕ) (X:ℕ) :
    mass (S.image f) X ≤ ∑ j∈S,X/f j:=by
  have v:S.biUnion (fun j=>{f j})=S.image f:=by ext; simp [eq_comm]
  have z:=unite_le S (fun j=>{f j}) X
  rw [v] at z
  simpa [mass] using z

theorem Cost.across_bound (h:Cost S B) {f:ℕ→Finset ℕ} (g:∀p∈S,Cost (f p) A) :
    Cost (across S f) (A*B):=by
  intro X
  apply (unite_le _ _ _).trans
  rw [mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ (h X))
  rw [mass,mul_sum]
  apply sum_le_sum
  intro p hp
  apply (image_le _ _ _).trans
  simpa only [mass,Nat.div_div_eq_div_mul] using g p hp (X/p)

theorem Cost.combine (h:Cost S B) (g:Cost T A) : Cost (join S T) (A*B) :=
  h.across_bound (fun _ _=>g)

end Torus.Distribution.Rank
