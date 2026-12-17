"""Cross-check the polynomial against a direct quotient by permutations."""
from itertools import permutations, product
from collections import Counter
from pathlib import Path
import csv
import unittest

from local_count import count

HERE = Path(__file__).parent


def proper(w):
    return all(w[i-1] != w[j-1] or w[i-1] != w[i+j-1]
               for i in range(1, len(w)//2+1) for j in range(i, len(w)+1-i))


def canon(w):
    table = {}
    return ''.join(table.setdefault(x, str(len(table)+1)) for x in w)


class LocalTests(unittest.TestCase):
    def test_all_nine(self):
        labels = "123"
        partitions = {canon(w) for w in product(labels, repeat=9)
                      if len(set(w)) == 3 and proper(w)}
        images = [[w.translate(str.maketrans(labels, ''.join(p)))
                   for p in permutations(labels)] for w in partitions]
        for ref in partitions:
            radius = min(Counter(ref).values()) - 1
            d = Counter(min(sum(a != b for a,b in zip(ref,s)) for s in orbit)
                        for orbit in images)
            self.assertEqual(count(ref, radius), tuple(d[i] for i in range(radius+1)))
        self.assertEqual(count('121313223', 2), (1,5,15))
        self.assertTrue(proper('321113223'))
        self.assertFalse(proper('121113223'))
        self.assertTrue(proper("321313223"))
        self.assertTrue(proper("121313323"))
        self.assertFalse(proper('321313323'))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            count("121313223", 3)
        with self.assertRaises(ValueError):
            count("111222333", 1)

    def test_545(self):
        for name in ['product','catalogue']:
            ref = (HERE / (name+'.txt')).read_text().strip()
            with (HERE / (name+'.csv')).open() as f:
                rows = list(csv.DictReader(f))
            expected = tuple(int(r['exact']) for r in rows)
            self.assertEqual(len(expected), 11)
            for radius in (0, 2, 6, 10):
                self.assertEqual(count(ref, radius), expected[:radius+1])
            self.assertEqual([sum(expected[:i+1]) for i in range(11)],
                             [int(r['cumulative']) for r in rows])
            self.assertEqual(count(ref.translate(str.maketrans("123456","362154")),10),
                             expected)


if __name__ == "__main__":
    unittest.main()
