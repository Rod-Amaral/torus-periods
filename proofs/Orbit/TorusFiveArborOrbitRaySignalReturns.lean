import TorusFiveArborOrbitRaySignalEnough
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


def Returns (f:ℕ→Prop) (T:ℕ):Prop:=0<T ∧ ∀n,0<n → (f (n+T) ↔ f n)

theorem Returns.shift {f:ℕ→Prop} (H:Returns f T) (hn:0<n) (k:ℕ):f (n+T*k) ↔ f n:=by
  induction k with
  | zero=>simp
  | succ k ih=>rw [Nat.mul_succ,←Nat.add_assoc,H.2 _ (Nat.add_pos_left hn _),ih]

theorem recovers (hm:1<m) (f:ℕ→Prop)
    (capture:∀n,0<n → Boundary m n → f n)
    (exclude:∀n,0<n → f n → ¬Saturated m n)
    (H:Returns f T):SetPeriod m T:=by
  apply enough hm H.1
  intro n N _ B q F
  have Q:=(Nat.mem_primeFactors.mp F).1
  by_contra! L
  have D:ordProj[q] T∣n:=(Q.pow_dvd_iff_le_factorization N.ne').mpr L
  let s:=n/ordProj[q] T
  have V:0<s:=Nat.div_pos (Nat.le_of_dvd N D) (Nat.ordProj_pos _ _)
  have E:s*ordProj[q] T=n:=Nat.div_mul_cancel D
  obtain ⟨k,X⟩:=revisit Q V H.1 ((period m).factorization q)
  rw [E] at X
  have J:=Nat.add_pos_left N (T*k)
  have Y:=(Q.pow_dvd_iff_le_factorization J.ne').mp ((dvd_mul_left ..).trans X)
  exact exclude _ J ((H.shift N k).mpr (capture _ N B))
    (saturated_of_large hm (working_period hm) J F Y)

theorem rises_iff (hm:1<m):Returns (Rises m) T ↔ SetPeriod m T:=by
  refine ⟨recovers hm _ (fun _ N B=>B.rises N) (fun _ N B=>B.strict N),fun X=>?_⟩
  have H:=(setPeriod_iff hm).mp X
  refine ⟨H.1,fun n N=>?_⟩
  unfold Rises
  apply forall_congr'
  intro q
  apply forall_congr'
  intro F
  rw [H.2 _ N,add_mul,H.multiple (Nat.mul_pos N (Nat.mem_primeFactors.mp F).1.pos) q]

theorem boundary_iff (hm:1<m):Returns (Boundary m) T ↔ SetPeriod m T:=by
  refine ⟨recovers hm _ (fun _ _ B=>B) (fun _ _ B=>B.1),fun X=>?_⟩
  have H:=(indicator_iff hm).mpr X
  refine ⟨H.1,fun n N=>?_⟩
  unfold Boundary
  rw [H.2 _ N]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  apply forall_congr'
  intro F
  rw [add_mul,H.shift (Nat.mul_pos N (Nat.mem_primeFactors.mp F).1.pos) q]

end Torus.Indicator
