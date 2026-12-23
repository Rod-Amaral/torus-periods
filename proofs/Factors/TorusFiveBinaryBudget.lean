import TorusFloor

/-! Charging short and long directions in a cap of any size. -/
namespace Torus.BinaryBudget
open Finset Shear
open scoped Classical
variable {a h j k : ℕ} {f : Fin k → Point} {u : Fin k}

noncomputable def fee (a h : ℕ) (A B v : Point) : ℕ :=
  if OnRay (2^a) (2^(a+h)) A B v then 1 else 0
noncomputable def costAt (a h : ℕ) (A B : Point) : ℕ :=
  (∑ l ∈ range h, ∑ t ∈ units 2 a, fee a h A B (t.val,(2:ℤ)^(l+1))) +
    ∑ t ∈ nonunits 2 a, fee a h A B (1,(2:ℤ)^h*t.val)

theorem charge {A B : Point} (hj : j<a) (close' : close 2 j (B.1-A.1) (B.2-A.2)) :
    2^j ≤ costAt a h A B := by
  let z : Ix 2 a := ⟨0,by positivity⟩
  let one : Ix 2 a := ⟨1,by have := Nat.two_pow_pos a;omega⟩
  have ne : z≠one := by intro e;have := congrArg Fin.val e;exact (by decide : (0:ℕ)≠1) this
  let g (i : Ix 2 a) : Point := if i=z then A else B
  have he : one ∈ selected 2 a j g z := mem_filter.mpr ⟨mem_univ _,by simpa [g,ne.symm]⟩
  have hz := degree_ge Nat.prime_two hj h he
  simpa [degree,mark,g,ne,ne.symm,costAt,fee] using hz

theorem limit (ha : 0<a) (c : Cap (2^a) (2^(a+h)) f)
    (S : Finset (Fin k)) (out : u∉S) :
    (∑ i ∈ S, costAt a h (f u) (f i)) ≤ h*(2^a-2^(a-1))+2^(a-1) := by
  have single (v : Point) : (∑ i ∈ S, fee a h (f u) (f i) v) ≤ 1 := by
    unfold fee
    rw [← card_filter]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi,t,tx,ty⟩ := mem_filter.mp hi
    obtain ⟨mj,l,lx,ly⟩ := mem_filter.mp hj
    by_contra ne
    exact c u i j (fun e => out (e.symm ▸ mi)) (fun e => out (e.symm ▸ mj)) ne
      ⟨t,l,v.1,v.2,tx,ty,lx,ly⟩
  obtain ⟨hu,hn⟩ := sizes Nat.prime_two ha
  unfold costAt
  rw [sum_add_distrib,←hu,←hn]
  apply Nat.add_le_add
  · rw [sum_comm]
    have he : h*(units 2 a).card = ∑ _l ∈ range h, (units 2 a).card := by simp
    rw [he]
    apply sum_le_sum
    intro l _
    rw [sum_comm]
    simpa using sum_le_card_nsmul (units 2 a)
      (fun t => ∑ i ∈ S, fee a h (f u) (f i) (t.val,(2:ℤ)^(l+1))) 1
      (fun _ _ => single _)
  rw [sum_comm]
  simpa using sum_le_card_nsmul (nonunits 2 a)
    (fun t => ∑ i ∈ S, fee a h (f u) (f i) (1,(2:ℤ)^h*t.val)) 1
    (fun _ _ => single _)

def long (a : ℕ) (A B : Point) := hits (2^a) (B.1-A.1) (B.2-A.2)

theorem capacity {n : ℕ} (c : Cap (2^a) n f)
    (S : Finset (Fin k)) (out : u∉S) :
    (∑ i ∈ S, long a (f u) (f i)) ≤ 2^a := by
  unfold long hits
  rw [sum_comm]
  have small (t : Fin (2^a)) : (∑ i ∈ S, if (f i).1-(f u).1 ≡ (t.val:ℤ)*((f i).2-(f u).2)
      [ZMOD (2^a:ℕ)] then 1 else 0 : ℕ) ≤ 1 := by
    rw [←card_filter]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi,ei⟩ := mem_filter.mp hi
    obtain ⟨mj,ej⟩ := mem_filter.mp hj
    by_contra ne
    exact c u i j (fun e => out (e.symm ▸ mi)) (fun e => out (e.symm ▸ mj)) ne
      ⟨(f i).2-(f u).2,(f j).2-(f u).2,t.val,1,
        by rw [mul_comm];exact ei,by simp,by rw [mul_comm];exact ej,by simp⟩
  simpa using sum_le_sum (s:=univ) (fun t _ => small t)

theorem lower {A B : Point} (hj : j<a)
    (x : (2:ℤ)^j ∣ B.1-A.1) (y : (2:ℤ)^j ∣ B.2-A.2)
    (ne : ¬ (2:ℤ)^(j+1) ∣ B.2-A.2) : long a A B = 2^j := by
  rw [long,hits_eq (by positivity),gcd_at Nat.prime_two hj y ne]
  simp [x]

#print axioms charge
#print axioms limit
#print axioms capacity
end Torus.BinaryBudget
