import IP.Encoding

/-!
# Packets at the bounded decision interface

A request contains the dimension, number of rows, box radius, unary
precision and signed integer rows. A reply is a single bit. The size
lemma uses exactly the quantity charged by the recovery analysis.
-/

namespace IP.Encoding

variable {n : Nat}

private def signedRow (r : Row n) := integer r.b ++ vector integer r.a

def query (p : System n) (B k : Nat) : List Bool :=
  natural n ++ natural p.length ++ natural B ++ unary k ++ p.flatMap signedRow

structure Query where
  dim : Nat
  constraints : System dim
  radius : Nat
  exponent : Nat

private def readSigned (n : Nat) : Nat → Reader (System n)
  | 0, xs => some ([], xs)
  | m+1, xs => do
    let (b, xs) ← readInt xs
    let (a, xs) ← readVector readInt n xs
    let (p, rest) ← readSigned n m xs
    return (⟨a,b⟩ :: p, rest)

def readQuery : Reader Query := fun xs => do
  let (n, xs) ← readNat xs
  let (m, xs) ← readNat xs
  let (B, xs) ← readNat xs
  let (k, xs) ← readUnary xs
  let (p, rest) ← readSigned n m xs
  return (⟨n,p,B,k⟩,rest)

@[simp] theorem read_query (p : System n) (B k : Nat) (rest : List Bool) :
    readQuery (query p B k ++ rest) = some (⟨n,p,B,k⟩,rest) := by
  have rows : readSigned n p.length (p.flatMap signedRow ++ rest) = some (p,rest) := by
    induction p with
    | nil => rfl
    | cons r tail ih =>
      simp [signedRow, List.append_assoc, readSigned, read_integer, read_vector read_integer, ih]
  simp [readQuery, query, List.append_assoc, read_natural, read_unary, rows]

theorem query_length (p : System n) (B k : Nat) :
    Recovery.queryBits p B + k + 1 ≤ (query p B k).length ∧
    (query p B k).length ≤ 2 * Recovery.queryBits p B + k + 1 := by
  have row (r : Row n) :
      Recovery.rowBits r ≤ (signedRow r).length ∧
      (signedRow r).length ≤ 2 * Recovery.rowBits r := by
    unfold Recovery.rowBits signedRow vector
    rw [List.length_append, integer_length]
    induction List.finRange n with
    | nil => simp; omega
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons,
        List.length_append, integer_length]
      omega
  have rows : (p.map Recovery.rowBits).sum ≤ (p.flatMap signedRow).length ∧
      (p.flatMap signedRow).length ≤ 2 * (p.map Recovery.rowBits).sum := by
    induction p with
    | nil => simp
    | cons r rs ih =>
      have := row r
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
      omega
  simp only [query, Recovery.queryBits, List.length_append, natural_length, unary_length]
  omega

end IP.Encoding
